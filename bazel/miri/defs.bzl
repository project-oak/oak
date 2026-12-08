#
# Copyright 2026 The Project Oak Authors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#

"""Clean-room Bazel rules and aspect for running Rust unit tests under Miri."""

load("@bazel_skylib//lib:paths.bzl", "paths")
load(
    "@rules_rust//rust:rust_common.bzl",
    "CrateGroupInfo",
    "DepInfo",
    "rust_common",
)
load(":sysroot.bzl", "MiriSysrootInfo")

MiriCrateInfo = provider(
    doc = "Miri compilation outputs and metadata for a Rust crate.",
    fields = {
        "crate_features": "list[str]: Feature flags configured on the target rule.",
        "crate_info": "CrateInfo: Underlying rules_rust CrateInfo.",
        "data_runfiles": "runfiles: Transitive non-macro runtime data runfiles.",
        "direct_deps": "depset[MiriCrateInfo]: Direct Rust and proc-macro Miri dependencies.",
        "rlib": "Optional[File]: Compiled Miri .rlib (or native .so for proc-macro, None for non-rlib/test crate).",
        "rustc_flags": "list[str]: Additional rustc flags configured on the target rule.",
        "transitive_rlibs": "depset[File]: Transitive Miri .rlib and proc-macro .so outputs.",
        "use_libtest_harness": "bool: Whether the test target uses Rust's libtest harness.",
    },
)

MiriGroupInfo = provider(
    doc = "Miri dependency group mirroring rust_library_group.",
    fields = {
        "crates": "depset[MiriCrateInfo]: Member crates in the group.",
    },
)

_COVERAGE_ENV_VARS = (
    "LLVM_PROFILE_FILE",
    "COVERAGE_DIR",
    "COVERAGE_MANIFEST",
    "GCOV_PREFIX",
    "GCOV_PREFIX_STRIP",
    "RUST_LLVM_COV",
    "RUST_LLVM_PROFDATA",
    "GENERATE_LLVM_LCOV",
    "CC_CODE_COVERAGE_SCRIPT",
)

def _crate_hash(label):
    return "m" + str(abs(hash(str(label))))

def _get_dirname(f):
    return f.dirname

def _short_dir(f):
    return paths.dirname(f.short_path)

def _shell_quote(s):
    return "'" + s.replace("'", "'\\''") + "'"

def _runfiles_arg(prefix, short_path):
    return (_shell_quote(prefix) if prefix else "") + '"$RUNFILES_ROOT/"' + _shell_quote(short_path)

def _bash_pw_expr(val):
    if "${pwd}" not in val:
        return _shell_quote(val)
    return '"$RUNFILES_ROOT"'.join([_shell_quote(part) for part in val.split("${pwd}")])

def _manifest_dir_short(label):
    if label.workspace_root and label.workspace_name:
        parts = ["..", label.workspace_name] + [c for c in label.package.split("/") if c]
    else:
        parts = [c for c in label.package.split("/") if c]
    return "/".join(parts)

def _is_proc_macro(ci):
    return ci.type == "proc-macro" and not ci.is_test

def _direct_build_info(crate_info):
    deps = crate_info.deps.to_list() if type(crate_info.deps) == "depset" else list(crate_info.deps)
    for dep in deps:
        if dep.build_info:
            return dep.build_info
    return None

def _rewrite_execpaths_for_runfiles(val, output_roots):
    for root in output_roots:
        val = val.replace("${pwd}/" + root + "/external/", "${pwd}/../")
        val = val.replace("${pwd}/" + root + "/", "${pwd}/")
    return val.replace("${pwd}/external/", "${pwd}/../")

def _filter_rustc_flags(flags):
    res = []
    i = 0
    for _ in range(len(flags)):
        if i >= len(flags):
            break
        f = flags[i]
        if f == "--sysroot":
            i += 2
            continue
        if f in ("-C", "--codegen") and i + 1 < len(flags) and flags[i + 1].startswith("strip="):
            i += 2
            continue
        if f.startswith("--sysroot=") or f.startswith("-Cstrip=") or f.startswith("--codegen=strip="):
            i += 1
            continue
        res.append(f)
        i += 1
    return res

def _collect_target_flags(crate_info, crate_features, rustc_flags, toolchain):
    flags = ['--cfg=feature="{}"'.format(f) for f in crate_features]
    if not (crate_info.is_test or getattr(toolchain, "_no_std", "off") == "off"):
        flags.append('--cfg=feature="no_std"')

    # Intentionally avoid a Starlark transition (collect_cfgs) and CLI
    # extra_rustc_flag(s) so Miri never triggers universal ST-* config forks
    # or inherits incompatible sanitizer/linker flags. Only propagate --cfg
    # flags configured on the active Rust toolchain.
    tc_flags = list(toolchain.extra_rustc_flags) + list(
        toolchain.extra_rustc_flags_for_crate_types.get(crate_info.type, []),
    )
    i = 0
    for _ in range(len(tc_flags)):
        if i >= len(tc_flags):
            break
        f = tc_flags[i]
        if f == "--cfg" and i + 1 < len(tc_flags):
            flags.append("--cfg=" + tc_flags[i + 1])
            i += 2
        elif f.startswith("--cfg="):
            flags.append(f)
            i += 1
        else:
            i += 1

    flags.extend(_filter_rustc_flags(rustc_flags))
    return flags

def _collect_miri_deps(ctx):
    data_runfiles = ctx.runfiles(
        files = getattr(ctx.rule.files, "data", []),
    ).merge_all([
        d[DefaultInfo].default_runfiles
        for d in getattr(ctx.rule.attr, "data", [])
        if d[DefaultInfo].default_runfiles != None
    ])

    direct_deps_transitive = []
    transitive_rlibs = []
    crate_target = getattr(ctx.rule.attr, "crate", None)
    if crate_target and MiriCrateInfo in crate_target:
        crate_miri = crate_target[MiriCrateInfo]
        direct_deps_transitive.append(crate_miri.direct_deps)
        transitive_rlibs.append(crate_miri.transitive_rlibs)
        if crate_miri.data_runfiles != None:
            data_runfiles = data_runfiles.merge(crate_miri.data_runfiles)

    dep_targets = list(getattr(ctx.rule.attr, "deps", [])) + list(getattr(ctx.rule.attr, "proc_macro_deps", []))
    expanded_targets = []
    for t in dep_targets:
        if MiriGroupInfo in t:
            for member in t[MiriGroupInfo].crates.to_list():
                expanded_targets.append(member)
        else:
            expanded_targets.append(t)

    direct_dep_list = []
    for t in expanded_targets:
        if type(t) == "Target":
            if MiriCrateInfo not in t:
                continue
            mc = t[MiriCrateInfo]
        else:
            mc = t

        if _is_proc_macro(mc.crate_info):
            if mc.rlib:
                direct_dep_list.append(mc)
                transitive_rlibs.append(depset([mc.rlib]))
        else:
            if mc.rlib:
                direct_dep_list.append(mc)
                transitive_rlibs.append(depset([mc.rlib], transitive = [mc.transitive_rlibs]))
            else:
                transitive_rlibs.append(mc.transitive_rlibs)
            if mc.data_runfiles != None:
                data_runfiles = data_runfiles.merge(mc.data_runfiles)

    return struct(
        data_runfiles = data_runfiles,
        direct_deps = depset(direct_dep_list, transitive = direct_deps_transitive),
        transitive_rlibs = depset(transitive = transitive_rlibs),
    )

def _miri_aspect_impl(target, ctx):
    if CrateGroupInfo in target:
        members = []
        transitive = []
        for dep in getattr(ctx.rule.attr, "deps", []):
            if MiriCrateInfo in dep:
                members.append(dep[MiriCrateInfo])
            elif MiriGroupInfo in dep:
                transitive.append(dep[MiriGroupInfo].crates)
        return [MiriGroupInfo(crates = depset(members, transitive = transitive))]

    if rust_common.crate_info in target:
        crate_info = target[rust_common.crate_info]
    elif rust_common.test_crate_info in target:
        crate_info = target[rust_common.test_crate_info].crate
    else:
        return []

    rustc_flags = list(getattr(ctx.rule.attr, "rustc_flags", []))
    crate_features = list(getattr(ctx.rule.attr, "crate_features", []))

    deps_info = _collect_miri_deps(ctx)
    is_pm = _is_proc_macro(crate_info)
    if is_pm or crate_info.is_test or crate_info.type not in ("lib", "rlib"):
        return [MiriCrateInfo(
            crate_features = crate_features,
            crate_info = crate_info,
            data_runfiles = deps_info.data_runfiles,
            direct_deps = deps_info.direct_deps,
            rlib = crate_info.output if is_pm else None,
            rustc_flags = rustc_flags,
            transitive_rlibs = deps_info.transitive_rlibs,
            use_libtest_harness = False if is_pm else getattr(ctx.rule.attr, "use_libtest_harness", True),
        )]

    sysroot_info = ctx.attr._miri_sysroot[MiriSysrootInfo]
    toolchain = ctx.toolchains["@rules_rust//rust:toolchain_type"]
    dep_info = target[DepInfo] if DepInfo in target else None
    bi = _direct_build_info(crate_info)
    chash = _crate_hash(ctx.label)
    out_rlib = ctx.actions.declare_file(
        "miri/{}/lib{}-{}.rlib".format(ctx.label.name, crate_info.name, chash),
    )

    pw_args = ctx.actions.args()
    pw_args.add("--subst", "pwd=${pwd}")
    pw_args.add("--subst", "exec_root=${exec_root}")
    pw_args.add("--subst", "output_base=${output_base}")

    extra_inputs = []
    if bi:
        if bi.out_dir:
            pw_args.add_all([bi.out_dir], before_each = "--out-dir", expand_directories = False)
            extra_inputs.append(bi.out_dir)
        if bi.rustc_env:
            pw_args.add("--env-file", bi.rustc_env)
            extra_inputs.append(bi.rustc_env)
        if bi.flags:
            pw_args.add("--arg-file", bi.flags)
            extra_inputs.append(bi.flags)
    for env_file in crate_info.rustc_env_files:
        pw_args.add("--env-file", env_file)
        extra_inputs.append(env_file)
    if toolchain.target_json:
        extra_inputs.append(toolchain.target_json)

    tool_args = ctx.actions.args()
    tool_args.add("--")
    tool_args.add(sysroot_info.miri)

    miri_args = ctx.actions.args()
    miri_args.set_param_file_format("multiline")
    miri_args.use_param_file("@%s", use_always = True)
    miri_args.add(crate_info.root)
    miri_args.add(crate_info.name, format = "--crate-name=%s")
    miri_args.add(crate_info.type, format = "--crate-type=%s")
    if crate_info.edition != "2015":
        miri_args.add(crate_info.edition, format = "--edition=%s")
    miri_args.add(toolchain.target_flag_value, format = "--target=%s")
    miri_args.add_all([sysroot_info.sysroot], format_each = "--sysroot=%s", expand_directories = False)
    miri_args.add(chash, format = "-Cmetadata=%s")
    miri_args.add(chash, format = "-Cextra-filename=-%s")
    miri_args.add(out_rlib, format = "-o%s")
    miri_args.add("--remap-path-prefix=${output_base}=.")
    miri_args.add("--remap-path-prefix=${pwd}=.")
    miri_args.add("--remap-path-prefix=${exec_root}=.")
    miri_args.add_all(_collect_target_flags(crate_info, crate_features, rustc_flags, toolchain))

    aliases = {k.label: v for k, v in crate_info.aliases.items()}
    for dep in deps_info.direct_deps.to_list():
        ext_name = aliases.get(dep.crate_info.owner, dep.crate_info.name)
        miri_args.add(dep.rlib, format = "--extern=" + ext_name + "=%s")

    miri_args.add_all(
        deps_info.transitive_rlibs,
        before_each = "-L",
        format_each = "dependency=%s",
        map_each = _get_dirname,
        uniquify = True,
    )

    env = dict(crate_info.rustc_env)
    lib_dir = "${pwd}/" + toolchain.sysroot + "/lib"
    env["MIRI_BE_RUSTC"] = "target"
    env["LD_LIBRARY_PATH"] = lib_dir
    env["DYLD_FALLBACK_LIBRARY_PATH"] = lib_dir

    transitive_inputs = [
        crate_info.srcs,
        crate_info.compile_data,
        deps_info.transitive_rlibs,
        toolchain.rustc_lib,
        depset([sysroot_info.sysroot]),
    ]
    if bi and bi.compile_data:
        transitive_inputs.append(bi.compile_data)
    if not getattr(toolchain, "_incompatible_do_not_include_data_in_compile_data", False):
        transitive_inputs.append(crate_info.data)
    if dep_info:
        if not getattr(toolchain, "_incompatible_do_not_include_transitive_data_in_compile_inputs", False):
            transitive_inputs.append(dep_info.transitive_data)
        transitive_inputs.append(dep_info.transitive_proc_macro_data)

    ctx.actions.run(
        executable = ctx.executable._process_wrapper,
        arguments = [pw_args, tool_args, miri_args],
        inputs = depset(direct = extra_inputs, transitive = transitive_inputs),
        outputs = [out_rlib],
        env = env,
        tools = [sysroot_info.miri],
        mnemonic = "MiriCompile",
        progress_message = "Miri compiling {} ({})".format(ctx.label.name, crate_info.name),
    )

    return [MiriCrateInfo(
        crate_features = crate_features,
        crate_info = crate_info,
        data_runfiles = deps_info.data_runfiles,
        direct_deps = deps_info.direct_deps,
        rlib = out_rlib,
        rustc_flags = rustc_flags,
        transitive_rlibs = deps_info.transitive_rlibs,
        use_libtest_harness = True,
    )]

_miri_aspect = aspect(
    implementation = _miri_aspect_impl,
    attr_aspects = ["deps", "proc_macro_deps", "crate"],
    attrs = {
        "_miri_sysroot": attr.label(
            default = Label("//bazel/miri:miri_sysroot"),
            providers = [MiriSysrootInfo],
        ),
        "_process_wrapper": attr.label(
            default = Label("@rules_rust//util/process_wrapper"),
            executable = True,
            cfg = "exec",
        ),
    },
    toolchains = ["@rules_rust//rust:toolchain_type"],
)

def _rust_miri_test_impl(ctx):
    crate_target = ctx.attr.crate
    if MiriCrateInfo not in crate_target:
        fail("target {} did not produce MiriCrateInfo".format(crate_target.label))

    mc = crate_target[MiriCrateInfo]
    crate_info = mc.crate_info
    if _is_proc_macro(crate_info):
        fail("rust_miri_test cannot target a proc-macro crate directly: {}".format(crate_target.label))

    sysroot_info = ctx.attr._miri_sysroot[MiriSysrootInfo]
    toolchain = ctx.toolchains["@rules_rust//rust:toolchain_type"]
    dep_info = crate_target[DepInfo] if DepInfo in crate_target else None
    bi = _direct_build_info(crate_info)

    script = ctx.actions.declare_file(ctx.label.name + ".sh")

    arg_exprs = [
        _runfiles_arg("--sysroot=", sysroot_info.sysroot.short_path),
        _shell_quote("--crate-name=" + crate_info.name),
    ]
    if mc.use_libtest_harness:
        arg_exprs.append(_shell_quote("--test"))
    else:
        arg_exprs.append(_shell_quote("--crate-type=bin"))
        arg_exprs.append(_shell_quote("--cfg=test"))
    if crate_info.edition != "2015":
        arg_exprs.append(_shell_quote("--edition=" + crate_info.edition))
    if crate_info.wrapped_crate_type == "proc-macro" and crate_info.edition != "2015":
        arg_exprs.append(_shell_quote("--extern=proc_macro"))
    if toolchain.target_json:
        arg_exprs.append(_runfiles_arg("--target=", toolchain.target_json.short_path))
    else:
        arg_exprs.append(_shell_quote("--target=" + toolchain.target_flag_value))
    arg_exprs.append('"--out-dir=${TEST_TMPDIR:-/tmp}"')
    arg_exprs.append('"--remap-path-prefix=$RUNFILES_ROOT=."')

    for f in _collect_target_flags(crate_info, mc.crate_features, mc.rustc_flags, toolchain):
        arg_exprs.append(_shell_quote(f))

    aliases = {k.label: v for k, v in crate_info.aliases.items()}
    for dep in mc.direct_deps.to_list():
        ext_name = aliases.get(dep.crate_info.owner, dep.crate_info.name)
        arg_exprs.append(_runfiles_arg("--extern=" + ext_name + "=", dep.rlib.short_path))

    seen_dirs = {}
    for rlib in mc.transitive_rlibs.to_list():
        d = _short_dir(rlib)
        if d not in seen_dirs:
            seen_dirs[d] = True
            arg_exprs.append(_runfiles_arg("-Ldependency=", d))

    arg_exprs.append(_runfiles_arg("", crate_info.root.short_path))

    roots_set = {}
    for root_dir in [ctx.bin_dir.path, ctx.genfiles_dir.path]:
        if root_dir:
            roots_set[root_dir] = True
    for f in crate_info.srcs.to_list() + crate_info.compile_data.to_list() + crate_info.data.to_list():
        if f.root.path:
            roots_set[f.root.path] = True
    output_roots = sorted(roots_set.keys(), key = lambda r: -len(r))

    env = dict(crate_info.rustc_env)
    inherited_env = []
    if RunEnvironmentInfo in crate_target:
        run_env_info = crate_target[RunEnvironmentInfo]
        for k, v in run_env_info.environment.items():
            if k == "CARGO_MANIFEST_DIR" or k in _COVERAGE_ENV_VARS:
                continue
            env[k] = v
        inherited_env = list(run_env_info.inherited_environment)

    manifest = _manifest_dir_short(crate_target.label)
    manifest_expr = _runfiles_arg("", manifest) if manifest else '"$RUNFILES_ROOT"'

    env_exports = []
    for k, v in sorted(env.items()):
        if k == "CARGO_MANIFEST_DIR":
            continue
        rewritten = _rewrite_execpaths_for_runfiles(v, output_roots)
        env_exports.append("export {}={}".format(k, _bash_pw_expr(rewritten)))

    direct_bi_files = []
    out_dir_short = ""
    build_flags_short = ""
    env_file_shorts = []
    if bi:
        if bi.out_dir:
            direct_bi_files.append(bi.out_dir)
            out_dir_short = bi.out_dir.short_path
        if bi.flags:
            direct_bi_files.append(bi.flags)
            build_flags_short = bi.flags.short_path
        if bi.rustc_env:
            direct_bi_files.append(bi.rustc_env)
            env_file_shorts.append(bi.rustc_env.short_path)
    for ef in crate_info.rustc_env_files:
        env_file_shorts.append(ef.short_path)

    ctx.actions.expand_template(
        template = ctx.file._runner_template,
        output = script,
        is_executable = True,
        substitutions = {
            "@ARGS@": "\n".join(["    " + expr for expr in arg_exprs]),
            "@BUILD_FLAGS_SHORT@": build_flags_short,
            "@CARGO_MANIFEST_DIR_EXPR@": manifest_expr,
            "@ENV_EXPORTS@": "\n".join(env_exports),
            "@ENV_FILES@": "\n".join(["    " + _shell_quote(p) for p in env_file_shorts]),
            "@MIRI@": sysroot_info.miri.short_path,
            "@MIRI_FLAGS@": "\n".join(["    " + _shell_quote(f) for f in ctx.attr.miri_flags]),
            "@OUT_DIR_SHORT@": out_dir_short,
            "@PROCESS_WRAPPER@": ctx.executable._process_wrapper.short_path,
            "@RUSTC_LIB_SHORT_DIR@": toolchain.sysroot_short_path + "/lib",
            "@TEST_ARGS@": "\n".join(["    " + _shell_quote(a) for a in ctx.attr.test_args]),
            "@USE_LIBTEST_HARNESS@": "1" if mc.use_libtest_harness else "0",
        },
    )

    direct_runfiles = (
        [
            ctx.executable._process_wrapper,
            sysroot_info.miri,
            sysroot_info.sysroot,
        ] +
        ([toolchain.target_json] if toolchain.target_json else []) +
        ctx.files.data +
        direct_bi_files +
        list(crate_info.rustc_env_files)
    )
    transitive_runfiles = [
        crate_info.srcs,
        crate_info.compile_data,
        mc.transitive_rlibs,
        toolchain.rustc_lib,
    ]
    if dep_info:
        transitive_runfiles.append(dep_info.transitive_proc_macro_data)
    if bi and bi.compile_data:
        transitive_runfiles.append(bi.compile_data)

    runfiles = ctx.runfiles(
        files = direct_runfiles,
        transitive_files = depset(transitive = transitive_runfiles),
    )
    if mc.data_runfiles != None:
        runfiles = runfiles.merge(mc.data_runfiles)
    for d in ctx.attr.data:
        if d[DefaultInfo].default_runfiles != None:
            runfiles = runfiles.merge(d[DefaultInfo].default_runfiles)

    providers = [
        DefaultInfo(
            executable = script,
            runfiles = runfiles,
        ),
    ]
    if inherited_env:
        providers.append(RunEnvironmentInfo(inherited_environment = inherited_env))
    return providers

_rust_miri_test = rule(
    implementation = _rust_miri_test_impl,
    test = True,
    attrs = {
        "crate": attr.label(
            aspects = [_miri_aspect],
            mandatory = True,
            providers = [[rust_common.crate_info], [rust_common.test_crate_info]],
        ),
        "data": attr.label_list(
            allow_files = True,
            default = [],
        ),
        "miri_flags": attr.string_list(
            default = [],
        ),
        "test_args": attr.string_list(
            default = [],
        ),
        "_miri_sysroot": attr.label(
            default = Label("//bazel/miri:miri_sysroot"),
            providers = [MiriSysrootInfo],
        ),
        "_process_wrapper": attr.label(
            default = Label("@rules_rust//util/process_wrapper"),
            executable = True,
            cfg = "exec",
        ),
        "_runner_template": attr.label(
            allow_single_file = True,
            default = Label("//bazel/miri:test_runner.sh.tpl"),
        ),
    },
    toolchains = ["@rules_rust//rust:toolchain_type"],
)

def rust_miri_test(name, crate, miri_flags = [], test_args = [], data = [], tags = [], **kwargs):
    """Runs an existing Rust library or test target under Miri.

    Args:
        name: Name of the test target.
        crate: Label of the `rust_test` or `rust_library` target to interpret under Miri.
        miri_flags: Extra flags passed to Miri (e.g. `["-Zmiri-disable-isolation"]`).
        test_args: Extra arguments forwarded to the Rust test harness after `--`.
        data: Additional runtime data files.
        tags: Bazel target tags (`"miri"` is appended automatically if absent).
        **kwargs: Additional common test attributes (`size`, `timeout`, `target_compatible_with`, etc.).
    """
    all_tags = list(tags)
    if "miri" not in all_tags:
        all_tags.append("miri")
    _rust_miri_test(
        name = name,
        crate = crate,
        data = data,
        miri_flags = miri_flags,
        tags = all_tags,
        test_args = test_args,
        **kwargs
    )

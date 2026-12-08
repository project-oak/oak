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

"""Rules for building an offline Miri sysroot against Oak's host toolchains."""

load("@rules_cc//cc:action_names.bzl", "CPP_LINK_EXECUTABLE_ACTION_NAME")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cc_toolchain")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")

MiriSysrootInfo = provider(
    doc = "Provides the prebuilt Miri sysroot and host Miri binary.",
    fields = {
        "miri": "File: The miri driver binary.",
        "sysroot": "File: TreeArtifact directory containing the built Miri sysroot.",
    },
)

_HostToolsInfo = provider(
    doc = "Host Rust and C linker tools resolved in the exec configuration.",
    fields = {
        "all_files": "depset[File]: Transitive host Rust and C toolchain files.",
        "cargo": "File: Host cargo binary.",
        "exec_triple": "str: Host target triple.",
        "linker_env": "dict[str, str]: Environment variables required by the host C linker.",
        "linker_wrapper": "Optional[File]: Wrapper script invoking the host C linker.",
        "rustc": "File: Host rustc binary.",
        "sysroot": "str: Exec-root-relative host rustc sysroot path.",
    },
)

_TWO_ARG_PATH_FLAGS = (
    "-L",
    "-B",
    "-isysroot",
    "--sysroot",
    "-isystem",
    "--gcc-install-dir",
    "-resource-dir",
)

_ATTACHED_EQ_PATH_FLAGS = (
    "--sysroot=",
    "--gcc-install-dir=",
    "-isysroot=",
    "-resource-dir=",
    "-fsanitize-ignorelist=",
)

_ATTACHED_SHORT_PATH_FLAGS = ("-L", "-B", "-isystem")

def _shell_quote(s):
    return "'" + s.replace("'", "'\\''") + "'"

def _is_abs_or_placeholder(val):
    return val.startswith("/") or val.startswith("__BAZEL_XCODE_")

def _execroot_expr(val):
    if _is_abs_or_placeholder(val):
        return _shell_quote(val)
    return '"$MIRI_EXEC_ROOT/"' + _shell_quote(val)

def _prefixed_execroot_expr(prefix, val):
    if _is_abs_or_placeholder(val):
        return _shell_quote(prefix + val)
    return _shell_quote(prefix) + '"$MIRI_EXEC_ROOT/"' + _shell_quote(val)

def _is_positional_path(arg):
    if arg.startswith("-") or _is_abs_or_placeholder(arg):
        return False
    return (
        arg.endswith(".a") or
        arg.endswith(".o") or
        arg.endswith(".so") or
        arg.endswith(".dylib") or
        ".so." in arg
    )

def _format_linker_arg(arg):
    for prefix in _ATTACHED_EQ_PATH_FLAGS:
        if arg.startswith(prefix):
            return _prefixed_execroot_expr(prefix, arg[len(prefix):])
    if arg.startswith("--ld-path="):
        val = arg[len("--ld-path="):]
        if "/" in val and not _is_abs_or_placeholder(val):
            return _prefixed_execroot_expr("--ld-path=", val)
        return _shell_quote(arg)
    for prefix in _ATTACHED_SHORT_PATH_FLAGS:
        if arg.startswith(prefix) and len(arg) > len(prefix):
            return _prefixed_execroot_expr(prefix, arg[len(prefix):])
    if _is_positional_path(arg):
        return _execroot_expr(arg)
    return _shell_quote(arg)

def _emit_host_linker_wrapper(ctx, linker_path, linker_args):
    wrapper = ctx.actions.declare_file(ctx.label.name + "_host_linker.sh")
    arg_exprs = []
    i = 0
    for _ in range(len(linker_args)):
        if i >= len(linker_args):
            break
        arg = linker_args[i]
        if arg in _TWO_ARG_PATH_FLAGS and i + 1 < len(linker_args):
            arg_exprs.append(_shell_quote(arg))
            arg_exprs.append(_execroot_expr(linker_args[i + 1]))
            i += 2
        else:
            arg_exprs.append(_format_linker_arg(arg))
            i += 1

    content = """\
#!/usr/bin/env bash
set -euo pipefail
: "${{MIRI_EXEC_ROOT:?MIRI_EXEC_ROOT must be set}}"
exec {linker} {args} "$@"
""".format(
        linker = _execroot_expr(linker_path),
        args = " ".join(arg_exprs),
    )
    ctx.actions.write(
        output = wrapper,
        content = content,
        is_executable = True,
    )
    return wrapper

def _miri_host_tools_impl(ctx):
    host_rust = ctx.toolchains["@rules_rust//rust:toolchain_type"]
    cc_toolchain = find_cc_toolchain(ctx, mandatory = False)

    wrapper = None
    linker_env = {}
    all_files_depsets = [host_rust.all_files]
    if cc_toolchain:
        feature_config = cc_common.configure_features(
            ctx = ctx,
            cc_toolchain = cc_toolchain,
            requested_features = ctx.features,
            unsupported_features = ctx.disabled_features,
        )
        linker_path = cc_common.get_tool_for_action(
            feature_configuration = feature_config,
            action_name = CPP_LINK_EXECUTABLE_ACTION_NAME,
        )
        link_vars = cc_common.create_link_variables(
            feature_configuration = feature_config,
            cc_toolchain = cc_toolchain,
            is_linking_dynamic_library = False,
        )
        linker_args = cc_common.get_memory_inefficient_command_line(
            feature_configuration = feature_config,
            action_name = CPP_LINK_EXECUTABLE_ACTION_NAME,
            variables = link_vars,
        )
        linker_env = cc_common.get_environment_variables(
            feature_configuration = feature_config,
            action_name = CPP_LINK_EXECUTABLE_ACTION_NAME,
            variables = link_vars,
        )
        if linker_path:
            wrapper = _emit_host_linker_wrapper(ctx, linker_path, linker_args)
        all_files_depsets.append(cc_toolchain.all_files)

    return [
        DefaultInfo(files = depset([wrapper] if wrapper else [])),
        _HostToolsInfo(
            rustc = host_rust.rustc,
            cargo = host_rust.cargo,
            sysroot = host_rust.sysroot,
            exec_triple = host_rust.exec_triple.str,
            linker_wrapper = wrapper,
            linker_env = linker_env,
            all_files = depset(transitive = all_files_depsets),
        ),
    ]

miri_host_tools = rule(
    implementation = _miri_host_tools_impl,
    fragments = ["cpp"],
    toolchains = [
        "@rules_rust//rust:toolchain_type",
        config_common.toolchain_type("@bazel_tools//tools/cpp:toolchain_type", mandatory = False),
    ],
)

def _miri_sysroot_impl(ctx):
    toolchain = ctx.toolchains["@rules_rust//rust:toolchain_type"]
    host_tools = ctx.attr._host_tools[_HostToolsInfo]
    sysroot_dir = ctx.actions.declare_directory(ctx.label.name)
    stdlibs_library_dir = ctx.file.cargo_toml.dirname

    env = dict(host_tools.linker_env)
    env.update({
        "HOST_RUSTC": host_tools.rustc.path,
        "HOST_CARGO": host_tools.cargo.path,
        "HOST_RUSTC_LIB_DIR": host_tools.sysroot + "/lib",
        "MIRI_BIN": ctx.file.miri.path,
        "CARGO_MIRI_BIN": ctx.file.cargo_miri.path,
        "STDLIBS_LIB_DIR": stdlibs_library_dir,
        "SYSROOT_OUT": sysroot_dir.path,
    })

    extra_inputs = []
    if toolchain.target_json:
        extra_inputs.append(toolchain.target_json)
        env["MIRI_TARGET_JSON"] = toolchain.target_json.path
        env["MIRI_TARGET"] = ""
    else:
        env["MIRI_TARGET"] = toolchain.target_flag_value
        env["MIRI_TARGET_JSON"] = ""

    tool_files = [ctx.file.miri, ctx.file.cargo_miri, ctx.file._setup_script]
    if host_tools.linker_wrapper:
        tool_files.append(host_tools.linker_wrapper)
        env["HOST_LINKER_WRAPPER"] = host_tools.linker_wrapper.path
        env["HOST_LINKER_ENV_VAR"] = "CARGO_TARGET_" + host_tools.exec_triple.upper().replace("-", "_") + "_LINKER"
    else:
        env["HOST_LINKER_WRAPPER"] = ""
        env["HOST_LINKER_ENV_VAR"] = ""

    tools = depset(
        direct = tool_files,
        transitive = [host_tools.all_files],
    )
    inputs = depset([ctx.file.cargo_toml] + ctx.files.library_srcs + extra_inputs)

    ctx.actions.run_shell(
        command = 'exec bash "$1"',
        arguments = [ctx.file._setup_script.path],
        inputs = inputs,
        outputs = [sysroot_dir],
        tools = tools,
        env = env,
        mnemonic = "MiriSysroot",
        progress_message = "Building offline Miri sysroot",
    )

    return [
        DefaultInfo(files = depset([sysroot_dir])),
        MiriSysrootInfo(
            miri = ctx.file.miri,
            sysroot = sysroot_dir,
        ),
    ]

miri_sysroot = rule(
    implementation = _miri_sysroot_impl,
    attrs = {
        "cargo_miri": attr.label(
            allow_single_file = True,
            cfg = "exec",
            mandatory = True,
        ),
        "cargo_toml": attr.label(
            allow_single_file = True,
            mandatory = True,
        ),
        "library_srcs": attr.label(
            allow_files = True,
            mandatory = True,
        ),
        "miri": attr.label(
            allow_single_file = True,
            cfg = "exec",
            mandatory = True,
        ),
        "_host_tools": attr.label(
            cfg = "exec",
            default = Label("//bazel/miri:host_tools"),
            providers = [_HostToolsInfo],
        ),
        "_setup_script": attr.label(
            allow_single_file = True,
            default = Label("//bazel/miri:sysroot_setup.sh"),
        ),
    },
    toolchains = ["@rules_rust//rust:toolchain_type"],
)

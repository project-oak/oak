# The expectation is that we build `base_image.Dockerfile` before this one.
# hadolint ignore=DL3007
FROM oak-containers-sysimage-base:latest AS nvidia-repos

SHELL ["/bin/bash", "-o", "pipefail", "-c"]

# We need to enable `contrib` for `nvidia-support`.
RUN sed -i -e '/^Components: main/cComponents: main contrib' \
    /etc/apt/sources.list.d/debian.sources

RUN apt-get --yes update \
    && apt-get install --yes --no-install-recommends \
    curl gpg ca-certificates

RUN curl -O -L https://developer.download.nvidia.com/compute/cuda/repos/debian13/x86_64/cuda-keyring_1.1-1_all.deb \
    && dpkg -i cuda-keyring_1.1-1_all.deb \
    && rm -f cuda-keyring_1.1-1_all.deb

# See https://docs.nvidia.com/datacenter/cloud-native/container-toolkit/latest/install-guide.html#installing-with-apt
RUN curl -fsSL https://nvidia.github.io/libnvidia-container/gpgkey | gpg --dearmor -o /usr/share/keyrings/nvidia-container-toolkit-keyring.gpg \
    && curl -s -L https://nvidia.github.io/libnvidia-container/stable/deb/nvidia-container-toolkit.list | \
    sed 's#deb https://#deb [signed-by=/usr/share/keyrings/nvidia-container-toolkit-keyring.gpg] https://#g' | \
    tee /etc/apt/sources.list.d/nvidia-container-toolkit.list

# Builds the kernel and the NVIDIA kernel modules. Only the results are copied
# into the system image, so none of the build dependencies need to be purged
# from it.
FROM nvidia-repos AS builder

ARG LINUX_KERNEL_VERSION

RUN apt-get --yes update \
    && apt-get install --yes --no-install-recommends \
    # Open (GSP-based) kernel modules: recommended for Hopper, and required for
    # confidential computing (CC) mode.
    nvidia-kernel-open-dkms \
    libc6-dev flex bison build-essential bc cpio kmod libncurses5-dev libelf-dev libssl-dev dwarves debhelper-compat rsync patch

COPY target/linux-${LINUX_KERNEL_VERSION}.tar.xz /tmp
COPY target/minimal.config /tmp
# The same patches as oak_containers/kernel/kernel.nix, copied by build-base.sh.
COPY target/kernel-patches/ /tmp/kernel-patches/

# Build the kernel from the same sources as oak_containers/kernel, and the
# NVIDIA modules against it. With CONFIG_MODVERSIONS=y, the modules only load
# into a kernel built by the same toolchain (symbol CRCs differ between Debian's
# gcc and the nix gcc used for the Oak Containers kernel: "nvidia: disagrees
# about version of symbol _printk"), so the image ships this kernel too, and
# build-base.sh copies it out to target/nvidia-bzImage.
# Installing the headers package already builds and installs the dkms modules
# (dkms's kernel header hook); `dkms autoinstall` makes sure of it.
RUN tar --directory=/tmp --extract --file /tmp/linux-${LINUX_KERNEL_VERSION}.tar.xz \
    && for p in /tmp/kernel-patches/*.patch; do patch --directory=/tmp/linux-${LINUX_KERNEL_VERSION} -p1 < "${p}"; done \
    && cp /tmp/minimal.config /tmp/linux-${LINUX_KERNEL_VERSION}/.config \
    && make --directory=/tmp/linux-${LINUX_KERNEL_VERSION} -j"$(nproc)" \
       KBUILD_BUILD_USER=user KBUILD_BUILD_HOST=host bindeb-pkg \
    && dpkg --install /tmp/linux-headers-${LINUX_KERNEL_VERSION}_${LINUX_KERNEL_VERSION}-1_amd64.deb \
    && dkms autoinstall -k ${LINUX_KERNEL_VERSION} \
    && test -f /lib/modules/${LINUX_KERNEL_VERSION}/updates/dkms/nvidia.ko \
    && mkdir /debs \
    && cp /tmp/linux-image-${LINUX_KERNEL_VERSION}_${LINUX_KERNEL_VERSION}-1_amd64.deb /debs/

FROM nvidia-repos

ARG LINUX_KERNEL_VERSION

COPY --from=builder /debs /tmp/debs

# nvidia-driver-cuda is NVIDIA's compute-only (headless) driver: the CUDA and
# NVML libraries, nvidia-smi, nvidia-persistenced, and nvidia-kernel-support,
# whose udev rule loads the kernel modules and creates the /dev/nvidia* nodes
# when the GPU appears. The open kernel modules load their GSP firmware from
# firmware-nvidia-gsp.
RUN apt-get --yes update \
    && apt-get install --yes --no-install-recommends \
    kmod nvidia-driver-cuda libcuda1 firmware-nvidia-gsp nvidia-container-toolkit \
    /tmp/debs/*.deb \
    # Cleanup
    && apt-get clean \
    && rm --recursive --force /var/lib/apt/lists/* /tmp/debs

COPY --from=builder /lib/modules/${LINUX_KERNEL_VERSION}/updates /lib/modules/${LINUX_KERNEL_VERSION}/updates
RUN depmod ${LINUX_KERNEL_VERSION}

# Generate /etc/cdi/nvidia.json for the orchestrator, after setting the GPU's
# confidential computing ready state.
RUN systemctl enable nvidia-ctk.service nvidia-cc-ready.service

# Only nvidia-persistenced may open the GPU before it holds it: when the last
# client closes the GPU, the driver tears it down, which in confidential
# computing mode can't be undone without a reset ("RmInitAdapter failed
# (0x22:0x56)"). nvidia-driver-cuda pulls in nvidia-powerd (Dynamic Boost, for
# notebooks), and nvidia-container-toolkit enables nvidia-cdi-refresh (which
# writes /var/run/cdi/nvidia.yaml; the orchestrator reads /etc/cdi/nvidia.json
# from nvidia-ctk.service instead). Both open the GPU as soon as it appears.
RUN systemctl mask nvidia-powerd.service nvidia-cdi-refresh.service nvidia-cdi-refresh.path

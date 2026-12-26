#
# Kernel and platform settings for the sandbox image. Adapted from
# projects/sel4-tutorials/settings.cmake:
# Copyright 2018, Data61, CSIRO (ABN 41 687 119 230)
#
# SPDX-License-Identifier: BSD-2-Clause
#
# AGENTIC_PLATFORM is pc99 (x86-64, the first implementation) or bcm2711 (AArch64 on a
# Raspberry Pi 4, the reference design in docs/spec/sandbox.md). Both are debug kernels
# without MCS, so no seL4 integrity or confidentiality proof covers either.
#
# AGENTIC_BENCHMARK selects a benchmark image (benchmarks/sandbox/README.md), which has
# the verified configuration instead, with the counters added.

include_guard(GLOBAL)

if(NOT SEL4_WORKSPACE)
  message(FATAL_ERROR "Set SEL4_WORKSPACE to the directory that scripts/sel4.sh fetch filled")
endif()

file(GLOB project_modules ${SEL4_WORKSPACE}/projects/*)
list(
  APPEND
    CMAKE_MODULE_PATH
    ${SEL4_WORKSPACE}/kernel
    ${SEL4_WORKSPACE}/tools/seL4/cmake-tool/helpers/
    ${SEL4_WORKSPACE}/tools/seL4/elfloader-tool/
    ${project_modules})

include(application_settings)

set(AGENTIC_PLATFORM "pc99" CACHE STRING "pc99 or bcm2711")
if(AGENTIC_PLATFORM STREQUAL "pc99")
  set(KernelArch "x86" CACHE STRING "" FORCE)
  set(KernelPlatform "pc99" CACHE STRING "" FORCE)
  set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
elseif(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # The board and hypervisor setting of configs/AARCH64_bcm2711_verified.cmake, with
  # the 2 GB of memory that QEMU's raspi4b has.
  set(RPI4_MEMORY "2048" CACHE STRING "" FORCE)
  set(KernelArch "arm" CACHE STRING "" FORCE)
  set(KernelPlatform "bcm2711" CACHE STRING "" FORCE)
  set(KernelSel4Arch "aarch64" CACHE STRING "" FORCE)
  set(KernelArmHypervisorSupport ON CACHE BOOL "" FORCE)
  ApplyData61ElfLoaderSettings(${KernelPlatform} ${KernelSel4Arch})
else()
  message(FATAL_ERROR "AGENTIC_PLATFORM must be pc99 or bcm2711")
endif()
include(${SEL4_WORKSPACE}/kernel/configs/seL4Config.cmake)

set(KernelRootCNodeSizeBits 16 CACHE STRING "")
set(LibSel4PlatSupportUseDebugPutChar true CACHE BOOL "" FORCE)
set(LibSel4MuslcSysDebugHalt FALSE CACHE BOOL "" FORCE)

set(AGENTIC_BENCHMARK "" CACHE STRING "empty, revoke or tool-call")
if(AGENTIC_BENCHMARK STREQUAL "")
  set(KernelNumDomains 1 CACHE STRING "" FORCE)
  ApplyCommonReleaseVerificationSettings(FALSE FALSE)
elseif(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # As configs/include/AARCH64_verified_include.cmake, where that differs from the defaults.
  # Two sizes that only concern the root task do differ: its CNode is larger (above), and it
  # is told of up to 230 memory regions. Devices take 39 of the first 50, which leaves
  # about 4 MB of ordinary memory, too little for this image.
  set(KernelNumDomains 16 CACHE STRING "" FORCE)
  set(KernelAllowSMCCalls ON CACHE BOOL "" FORCE)
  ApplyCommonReleaseVerificationSettings(TRUE TRUE)
  # The verified configuration has neither of these. They let user programs read the
  # cycle counter and the timer, which is a timing channel.
  set(KernelArmExportPMUUser ON CACHE BOOL "" FORCE)
  set(KernelArmExportVCNTUser ON CACHE BOOL "" FORCE)
else()
  message(FATAL_ERROR "the benchmark images support only AGENTIC_PLATFORM=bcm2711")
endif()
ApplyCommonSimulationSettings(${KernelSel4Arch})

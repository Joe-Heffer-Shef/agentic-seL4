#
# Kernel and platform settings for the sandbox image. Adapted from
# projects/sel4-tutorials/settings.cmake:
# Copyright 2018, Data61, CSIRO (ABN 41 687 119 230)
#
# SPDX-License-Identifier: BSD-2-Clause
#
# AGENTIC_PLATFORM is pc99 (x86-64, the first implementation) or bcm2711 (AArch64 on a
# Raspberry Pi 4, the reference design in docs/spec/sandbox.md). Neither has MCS.
#
# AGENTIC_KERNEL is debug or verified. A debug kernel prints and has debug system calls, so
# no seL4 integrity or confidentiality proof covers it. The verified kernel is for bcm2711
# only, and takes every setting but the size of the memory from seL4's own configuration
# file. scripts/sel4.sh sandbox-check compares the binary with a build from that file.
#
# AGENTIC_BENCHMARK selects a benchmark image (benchmarks/sandbox/README.md). It needs the
# verified configuration, and adds access to two counters.

include_guard(GLOBAL)

if(NOT SEL4_WORKSPACE)
  message(FATAL_ERROR "Set SEL4_WORKSPACE to the directory that scripts/sel4.sh fetch filled")
endif()

# The image that prints who holds what (evaluation/capabilities.py). On AArch64 the debug
# kernel's list stops at an assertion or leaves pages out, so that image has a kernel with
# corrections to that list alone. The others have the pinned sources as they are.
option(AGENTIC_SNAPSHOT "Print who holds what instead of starting" OFF)
set(KERNEL_SOURCE ${SEL4_WORKSPACE}/kernel)
if(AGENTIC_SNAPSHOT AND AGENTIC_PLATFORM STREQUAL "bcm2711")
  set(KERNEL_SOURCE ${CMAKE_BINARY_DIR}/kernel-source)
  file(REMOVE_RECURSE ${KERNEL_SOURCE})
  file(COPY ${SEL4_WORKSPACE}/kernel/ DESTINATION ${KERNEL_SOURCE} PATTERN .git EXCLUDE)
  execute_process(COMMAND patch --strip=1 --fuzz=0 --input=${CMAKE_CURRENT_LIST_DIR}/kernel-list.patch
                  WORKING_DIRECTORY ${KERNEL_SOURCE} RESULT_VARIABLE failed)
  if(failed)
    message(FATAL_ERROR "kernel-list.patch does not fit the kernel")
  endif()
endif()

file(GLOB project_modules ${SEL4_WORKSPACE}/projects/*)
list(
  APPEND
    CMAKE_MODULE_PATH
    ${KERNEL_SOURCE}
    ${SEL4_WORKSPACE}/tools/seL4/cmake-tool/helpers/
    ${SEL4_WORKSPACE}/tools/seL4/elfloader-tool/
    ${project_modules})

include(application_settings)

set(AGENTIC_PLATFORM "pc99" CACHE STRING "pc99 or bcm2711")
set(AGENTIC_KERNEL "debug" CACHE STRING "debug or verified")
if(NOT AGENTIC_KERNEL MATCHES "^(debug|verified)$")
  message(FATAL_ERROR "AGENTIC_KERNEL must be debug or verified")
endif()
if(AGENTIC_KERNEL STREQUAL "verified" AND NOT AGENTIC_PLATFORM STREQUAL "bcm2711")
  message(FATAL_ERROR "the verified kernel needs AGENTIC_PLATFORM=bcm2711")
endif()
if(AGENTIC_PLATFORM STREQUAL "pc99")
  set(KernelArch "x86" CACHE STRING "" FORCE)
  set(KernelPlatform "pc99" CACHE STRING "" FORCE)
  set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
elseif(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # The 1 GB of the smallest board. The image runs on larger ones too, and leaves the rest.
  set(RPI4_MEMORY "1024" CACHE STRING "" FORCE)
  if(AGENTIC_KERNEL STREQUAL "verified")
    # First, because it does not replace a setting that is there already.
    include(${SEL4_WORKSPACE}/kernel/configs/AARCH64_bcm2711_verified.cmake)
  endif()
  # The board and hypervisor setting of that file, for the debug kernel too.
  set(KernelArch "arm" CACHE STRING "" FORCE)
  set(KernelPlatform "bcm2711" CACHE STRING "" FORCE)
  set(KernelSel4Arch "aarch64" CACHE STRING "" FORCE)
  set(KernelArmHypervisorSupport ON CACHE BOOL "" FORCE)
  ApplyData61ElfLoaderSettings(${KernelPlatform} ${KernelSel4Arch})
else()
  message(FATAL_ERROR "AGENTIC_PLATFORM must be pc99 or bcm2711")
endif()
include(${KERNEL_SOURCE}/configs/seL4Config.cmake)

set(LibSel4MuslcSysDebugHalt FALSE CACHE BOOL "" FORCE)
# The library's heap is 1 MB by default, or 256 pages in every domain. No program of the
# sandbox allocates from it, and seL4's loader needs two slots for each page. With 64 KB, the
# agent image ran out of them on the debug kernel for bcm2711.
set(LibSel4MuslcSysMorecoreBytes 16384 CACHE STRING "" FORCE)
if(AGENTIC_KERNEL STREQUAL "verified")
  # The programs print through src/console.c instead.
  set(LibSel4PlatSupportUseDebugPutChar false CACHE BOOL "" FORCE)
  ApplyCommonReleaseVerificationSettings(TRUE TRUE)
else()
  set(KernelNumDomains 1 CACHE STRING "" FORCE)
  set(LibSel4PlatSupportUseDebugPutChar true CACHE BOOL "" FORCE)
  ApplyCommonReleaseVerificationSettings(FALSE FALSE)
endif()

set(AGENTIC_BENCHMARK "" CACHE STRING "empty, revoke or tool-call")
if(AGENTIC_BENCHMARK)
  if(NOT AGENTIC_KERNEL STREQUAL "verified")
    message(FATAL_ERROR "the benchmark images need AGENTIC_KERNEL=verified")
  endif()
  # The verified configuration has neither of these. They let user programs read the
  # cycle counter and the timer, which is a timing channel.
  set(KernelArmExportPMUUser ON CACHE BOOL "" FORCE)
  set(KernelArmExportVCNTUser ON CACHE BOOL "" FORCE)
endif()
ApplyCommonSimulationSettings(${KernelSel4Arch})

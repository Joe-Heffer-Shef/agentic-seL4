# Build settings of the sandbox image, loaded with `cmake -C`: a debug kernel
# for x86-64, which QEMU can run. This is not the verified configuration.

set(SEL4_SOURCES "${CMAKE_CURRENT_LIST_DIR}/../workspace" CACHE PATH
    "Checkout of sel4/tutorials-manifest.xml")
file(GLOB project_modules ${SEL4_SOURCES}/projects/*)
list(APPEND CMAKE_MODULE_PATH ${SEL4_SOURCES}/kernel
     ${SEL4_SOURCES}/tools/seL4/cmake-tool/helpers ${project_modules})
set(CMAKE_MODULE_PATH "${CMAKE_MODULE_PATH}" CACHE STRING "" FORCE)

include(application_settings)
set(KernelArch "x86" CACHE STRING "" FORCE)
set(KernelPlatform "pc99" CACHE STRING "" FORCE)
set(KernelSel4Arch "x86_64" CACHE STRING "" FORCE)
set(KernelNumDomains 1 CACHE STRING "" FORCE)
include(${SEL4_SOURCES}/kernel/configs/seL4Config.cmake)
ApplyCommonReleaseVerificationSettings(FALSE FALSE)
ApplyCommonSimulationSettings(x86_64)

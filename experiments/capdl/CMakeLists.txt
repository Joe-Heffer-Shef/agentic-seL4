# An experiment with seL4's capDL loader. Built by run.sh; not part of the sandbox.
# It uses the kernel settings of the sandbox image.

include(${CMAKE_CURRENT_SOURCE_DIR}/../../sandbox/system/settings.cmake)

cmake_minimum_required(VERSION 3.16)
project(capdl-experiment C ASM)

find_package(seL4 REQUIRED)
find_package(elfloader-tool REQUIRED)
find_package(musllibc REQUIRED)
find_package(util_libs REQUIRED)
find_package(seL4_libs REQUIRED)
find_package(capdl REQUIRED)

sel4_import_kernel()
elfloader_import_project()
musllibc_setup_build_environment_with_sel4runtime()
sel4_import_libsel4()
util_libs_import_libraries()
# The library's 1 MB heap is a page for each 4 KB of it, and the loader needs a slot for each.
set(LibSel4MuslcSysMorecoreBytes 16384 CACHE STRING "" FORCE)
sel4_libs_import_libraries()
# The loader wants this many free slots, whatever the specification needs. The default, 4096,
# is more than the kernel's root CNode has. Only a debug build checks.
set(CapDLLoaderMaxObjects 1024 CACHE STRING "" FORCE)
capdl_import_project()

set(LIBS sel4runtime sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug)
set(SYSTEM ${CMAKE_CURRENT_SOURCE_DIR}/../../sandbox/system)
set(CONSOLE "")
set(CONSOLE_PAGE "")
if(AGENTIC_KERNEL STREQUAL "verified")
  set(CONSOLE ${SYSTEM}/src/console.c)
  set(CONSOLE_PAGE --console)
endif()

foreach(program monitor client)
  add_executable(${program} src/${program}.c ${CONSOLE})
  target_include_directories(${program} PRIVATE ${SYSTEM}/include)
  target_compile_options(${program} PRIVATE -Wall -Wextra -Werror -Wno-unused-parameter)
  target_link_libraries(${program} ${LIBS})
endforeach()

set(SPEC ${CMAKE_BINARY_DIR}/experiment.cdl)
add_custom_command(
  OUTPUT ${SPEC}
  COMMAND
    ${CMAKE_COMMAND} -E env PYTHONPATH=${PYTHON_CAPDL_PATH} python3
    ${CMAKE_CURRENT_SOURCE_DIR}/spec.py ${KernelSel4Arch} $<TARGET_PROPERTY:object_sizes,FILE_PATH>
    $<TARGET_FILE:monitor> $<TARGET_FILE:client> ${SPEC} ${CONSOLE_PAGE}
  DEPENDS spec.py src/layout.h monitor client object_sizes)
add_custom_target(spec DEPENDS ${SPEC})
CapDLToolCFileGen(
  spec_c ${CMAKE_BINARY_DIR}/spec.c FALSE $<TARGET_PROPERTY:object_sizes,FILE_PATH> ${SPEC}
  ${CAPDL_TOOL} DEPENDS spec)

BuildCapDLApplication(
  C_SPEC ${CMAKE_BINARY_DIR}/spec.c ELF $<TARGET_FILE:monitor> $<TARGET_FILE:client> DEPENDS spec_c
  monitor client OUTPUT capdl-loader)
if(AGENTIC_PLATFORM STREQUAL "bcm2711")
  target_link_options(capdl-loader PRIVATE -Wl,-T,${SYSTEM}/pad_bcm2711.ld)
endif()

include(rootserver)
DeclareRootserver(capdl-loader)

configure_file(check_texts.py ${CMAKE_BINARY_DIR}/check COPYONLY)
if(AGENTIC_PLATFORM STREQUAL "bcm2711")
  file(READ ${SYSTEM}/simulate_bcm2711.py simulate)
  string(REPLACE "monitor-image" "capdl-loader-image" simulate "${simulate}")
  file(WRITE ${CMAKE_BINARY_DIR}/simulate "${simulate}")
else()
  include(simulation)
  GenerateSimulateScript()
endif()

# Builds the capability monitor and its test system into a bootable image.
# Normally run through `make check-monitor`; see scripts/sel4.sh.

cmake_minimum_required(VERSION 3.16.0)
include(settings.cmake)
project(agentic-sandbox C ASM)

find_package(seL4 REQUIRED)
find_package(musllibc REQUIRED)
sel4_import_kernel()
musllibc_setup_build_environment_with_sel4runtime()
sel4_import_libsel4()

add_compile_options(-std=gnu11 -Wall -Wextra -Werror)

# Protection domains: no C library and no run-time start-up code.
function(add_pd_program name)
  add_library(${name}_obj OBJECT harness/${name}.c)
  target_include_directories(${name}_obj PRIVATE monitor/include)
  target_link_libraries(${name}_obj PRIVATE sel4 sel4_autoconf muslc)
  target_compile_options(${name}_obj PRIVATE -O2 -ffreestanding)
  # No -z separate-code: a page per segment is enough, and keeps images small.
  add_custom_command(
    OUTPUT ${name}.elf
    COMMAND ${CMAKE_C_COMPILER} -static -nostdlib -no-pie -Wl,-Ttext-segment=0x400000
            -Wl,-z,max-page-size=0x1000 -Wl,--build-id=none -Wl,-s -o ${name}.elf
            $<TARGET_OBJECTS:${name}_obj> $<TARGET_FILE:sel4>
    DEPENDS ${name}_obj $<TARGET_OBJECTS:${name}_obj> sel4
    COMMAND_EXPAND_LISTS VERBATIM)
endfunction()
add_pd_program(supervisor)
add_pd_program(tenant)

add_executable(sandbox
  harness/main.c harness/probe.c harness/programs.S monitor/src/boot.c monitor/src/monitor.c)
target_include_directories(sandbox PRIVATE monitor/include)
target_link_libraries(sandbox sel4runtime sel4 sel4_autoconf muslc)
set(program_files ${CMAKE_CURRENT_BINARY_DIR}/supervisor.elf ${CMAKE_CURRENT_BINARY_DIR}/tenant.elf)
set_source_files_properties(harness/programs.S PROPERTIES
  OBJECT_DEPENDS "${program_files}"
  COMPILE_DEFINITIONS "SUPERVISOR_ELF=\"${CMAKE_CURRENT_BINARY_DIR}/supervisor.elf\";TENANT_ELF=\"${CMAKE_CURRENT_BINARY_DIR}/tenant.elf\"")

include(rootserver)
DeclareRootserver(sandbox)
include(simulation)
GenerateSimulateScript()

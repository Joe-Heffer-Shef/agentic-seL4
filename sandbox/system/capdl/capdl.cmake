# An image as a capDL specification: the monitor is a program like the others, and
# seL4's capDL loader is the root task. CMakeLists.txt includes this.

set(DESCRIPTION ${CMAKE_CURRENT_SOURCE_DIR}/capdl)
file(GLOB DESCRIPTION_FILES CONFIGURE_DEPENDS ${DESCRIPTION}/*.py)
file(GLOB DESCRIPTION_HEADERS CONFIGURE_DEPENDS ${SANDBOX}/*/include/agentic/*.h)
list(APPEND DESCRIPTION_FILES ${DESCRIPTION_HEADERS})
if(AGENTIC_AGENT)
  set(IMAGE agent)
  set(PROGRAMS supervisor-task agent-loop ${NETWORKED_TOOLS} sanitiser network clock random)
elseif(AGENTIC_SCENARIOS)
  set(IMAGE scenario)
  set(PROGRAMS driver domain tool sanitiser file-store credential-store code-exec ${NETWORKED_TOOLS})
  list(APPEND DESCRIPTION_FILES ${SCENARIO}/scenario.h)
elseif(AGENTIC_BENCHMARK)
  set(IMAGE benchmark)
  set(PROGRAMS driver client tool)
  list(APPEND DESCRIPTION_FILES ${BENCHMARK}/bench.h)
else()
  set(IMAGE sandbox)
  set(PROGRAMS supervisor agent file-store sanitiser credential-store code-exec)
endif()
set(WRITE_SPEC python3 ${DESCRIPTION}/write_spec.py ${IMAGE} ${AGENTIC_PLATFORM})
set(CONSOLE_PAGE "")
set(PLAIN_CSPACES "")
set(OTHER_LIMITS "")
if(AGENTIC_BENCHMARK)
  file(MAKE_DIRECTORY ${LIMITS}/include/agentic)
  set(OTHER_LIMITS --limits ${LIMITS}/include/agentic)
endif()
if(AGENTIC_SNAPSHOT)
  set(PLAIN_CSPACES --plain-cspaces)
endif()
if(AGENTIC_KERNEL STREQUAL "verified")
  set(CONSOLE_PAGE --console)
endif()

# What the monitor is told about its own capabilities.
set(TABLES ${CMAKE_BINARY_DIR}/start_tables.c)
add_custom_command(
  OUTPUT ${TABLES}
  COMMAND ${WRITE_SPEC} tables ${CMAKE_BINARY_DIR} ${TABLES} ${CONSOLE_PAGE} ${OTHER_LIMITS}
  DEPENDS ${DESCRIPTION_FILES} ${PROGRAMS})
add_process(monitor src/start.c ${TABLES} ${SANDBOX}/monitor/src/core.c
            ${SANDBOX}/monitor/src/serve.c ${MONITOR_PLATFORM} ${SNAPSHOT})

if(AGENTIC_SCENARIOS)
  target_include_directories(monitor PRIVATE ${SCENARIO}) # the tables check its numbers
elseif(AGENTIC_BENCHMARK)
  target_sources(monitor PRIVATE ${BENCHMARK}/forget.c)
  target_include_directories(monitor PRIVATE ${BENCHMARK})
  target_link_libraries(monitor sel4bench) # bench.h includes it
  use_warnings(monitor sel4bench)
endif()

list(APPEND PROGRAMS monitor)

# The loader contains the programs, and every page of it takes a slot of its CSpace. Without
# their debugging information there are enough slots left for the system.
set(STRIPPED ${CMAKE_BINARY_DIR}/programs)
file(MAKE_DIRECTORY ${STRIPPED})
set(files "")
foreach(program ${PROGRAMS})
  add_custom_command(
    OUTPUT ${STRIPPED}/${program}
    COMMAND ${CMAKE_OBJCOPY} --strip-debug $<TARGET_FILE:${program}> ${STRIPPED}/${program}
    DEPENDS ${program})
  list(APPEND files ${STRIPPED}/${program})
endforeach()

set(SPEC ${CMAKE_BINARY_DIR}/${IMAGE}.cdl)
set(PAGES ${CMAKE_BINARY_DIR}/start-pages)
add_custom_command(
  OUTPUT ${SPEC} ${PAGES}
  COMMAND
    ${CMAKE_COMMAND} -E env PYTHONPATH=${PYTHON_CAPDL_PATH} ${WRITE_SPEC} spec ${KernelSel4Arch}
    $<TARGET_PROPERTY:object_sizes,FILE_PATH> ${STRIPPED} ${SPEC} ${PAGES} ${CONSOLE_PAGE}
    ${PLAIN_CSPACES} ${OTHER_LIMITS}
  DEPENDS ${DESCRIPTION_FILES} ${files} object_sizes)
add_custom_target(spec DEPENDS ${SPEC} ${PAGES} ${files})
CapDLToolCFileGen(
  spec_c ${CMAKE_BINARY_DIR}/spec.c FALSE $<TARGET_PROPERTY:object_sizes,FILE_PATH> ${SPEC}
  ${CAPDL_TOOL} DEPENDS spec)

# The loader's main function, with one more call before it suspends itself.
get_target_property(LOADER_MAIN capdl_app_properties C_FILES)
file(READ ${LOADER_MAIN} text)
foreach(change "int main(void)\n|#include <agentic/capdl_finish.h>\n\nint main(void)\n"
               "    seL4_TCB_Suspend(|    agentic_capdl_finish(&capdl_spec, capdl_to_sel4_orig)\;\n    seL4_TCB_Suspend(")
  string(REPLACE "|" ";" change "${change}")
  list(GET change 0 old)
  list(GET change 1 new)
  string(FIND "${text}" "${old}" first)
  string(FIND "${text}" "${old}" last REVERSE)
  if(first EQUAL -1 OR NOT first EQUAL last)
    message(FATAL_ERROR "the capDL loader's main.c does not have \"${old}\" once")
  endif()
  string(REPLACE "${old}" "${new}" text "${text}")
endforeach()
file(WRITE ${CMAKE_BINARY_DIR}/capdl_loader_main.c "${text}")
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS ${LOADER_MAIN})
set_property(TARGET capdl_app_properties PROPERTY C_FILES ${CMAKE_BINARY_DIR}/capdl_loader_main.c)

BuildCapDLApplication(C_SPEC ${CMAKE_BINARY_DIR}/spec.c ELF ${PAGES} ${files} DEPENDS spec_c
                      OUTPUT ${ROOT_TASK})
target_sources(${ROOT_TASK} PRIVATE src/capdl_finish.c ${SNAPSHOT})
target_include_directories(${ROOT_TASK} PRIVATE ${SANDBOX}/monitor/include ${SANDBOX}/tools/include
                                                ${CMAKE_CURRENT_SOURCE_DIR}/include)
if(AGENTIC_SNAPSHOT)
  target_compile_definitions(${ROOT_TASK} PRIVATE AGENTIC_SNAPSHOT)
endif()

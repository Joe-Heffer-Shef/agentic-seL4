# An image as a capDL specification: the monitor is a program like the others, and
# seL4's capDL loader is the root task. CMakeLists.txt includes this.

set(DESCRIPTION ${CMAKE_CURRENT_SOURCE_DIR}/capdl)
file(GLOB DESCRIPTION_FILES CONFIGURE_DEPENDS ${DESCRIPTION}/*.py)
file(GLOB DESCRIPTION_HEADERS CONFIGURE_DEPENDS ${SANDBOX}/*/include/agentic/*.h)
list(APPEND DESCRIPTION_FILES ${DESCRIPTION_HEADERS})
if(AGENTIC_AGENT)
  set(IMAGE agent)
  set(PROGRAMS supervisor-task agent-loop ${NETWORKED_TOOLS} sanitiser network clock)
else()
  set(IMAGE sandbox)
  set(PROGRAMS supervisor agent file-store sanitiser credential-store code-exec)
endif()
set(WRITE_SPEC python3 ${DESCRIPTION}/write_spec.py ${IMAGE} ${AGENTIC_PLATFORM})
set(CONSOLE_PAGE "")
set(PLAIN_CSPACES "")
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
  COMMAND ${WRITE_SPEC} tables ${CMAKE_BINARY_DIR} ${TABLES} ${CONSOLE_PAGE}
  DEPENDS ${DESCRIPTION_FILES} ${PROGRAMS})
add_process(monitor src/start.c ${TABLES} ${SANDBOX}/monitor/src/core.c
            ${SANDBOX}/monitor/src/serve.c ${MONITOR_PLATFORM} ${SNAPSHOT})

list(APPEND PROGRAMS monitor)
set(SPEC ${CMAKE_BINARY_DIR}/${IMAGE}.cdl)
set(PAGES ${CMAKE_BINARY_DIR}/start-pages)
add_custom_command(
  OUTPUT ${SPEC} ${PAGES}
  COMMAND
    ${CMAKE_COMMAND} -E env PYTHONPATH=${PYTHON_CAPDL_PATH} ${WRITE_SPEC} spec ${KernelSel4Arch}
    $<TARGET_PROPERTY:object_sizes,FILE_PATH> ${CMAKE_BINARY_DIR} ${SPEC} ${PAGES} ${CONSOLE_PAGE}
    ${PLAIN_CSPACES}
  DEPENDS ${DESCRIPTION_FILES} ${PROGRAMS} object_sizes)
add_custom_target(spec DEPENDS ${SPEC} ${PAGES})
CapDLToolCFileGen(
  spec_c ${CMAKE_BINARY_DIR}/spec.c FALSE $<TARGET_PROPERTY:object_sizes,FILE_PATH> ${SPEC}
  ${CAPDL_TOOL} DEPENDS spec)

set(files ${PAGES})
foreach(program ${PROGRAMS})
  list(APPEND files $<TARGET_FILE:${program}>)
endforeach()
BuildCapDLApplication(C_SPEC ${CMAKE_BINARY_DIR}/spec.c ELF ${files} DEPENDS spec_c ${PROGRAMS}
                      OUTPUT ${ROOT_TASK})

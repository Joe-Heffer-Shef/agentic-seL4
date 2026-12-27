# The sandbox image. Built by scripts/sel4.sh sandbox-build.

include(${CMAKE_CURRENT_SOURCE_DIR}/settings.cmake)

cmake_minimum_required(VERSION 3.16)
project(agentic-sandbox C ASM)

find_package(seL4 REQUIRED)
find_package(elfloader-tool REQUIRED)
find_package(musllibc REQUIRED)
find_package(util_libs REQUIRED)
find_package(seL4_libs REQUIRED)

sel4_import_kernel()
elfloader_import_project()
musllibc_setup_build_environment_with_sel4runtime()
sel4_import_libsel4()
util_libs_import_libraries()
sel4_libs_import_libraries()

# Let seL4's capDL loader create the system from a specification (capdl/), in place of
# loader.c. The scenario image and the benchmark images have no other way to start.
option(AGENTIC_CAPDL "Start the image from a capDL specification" OFF)
if(AGENTIC_CAPDL)
  find_package(capdl REQUIRED)
  # The loader wants this many free slots, whatever the specification needs. The default,
  # 4096, is more than the kernel's root CNode has. Only a debug build checks.
  set(CapDLLoaderMaxObjects 1536 CACHE STRING "" FORCE)
  # A program's code and data can meet in one page, and a page can take a part of the setup.
  set(CapDLLoaderFillsPerFrame 4 CACHE STRING "" FORCE)
  capdl_import_project()
endif()

set(SANDBOX ${CMAKE_CURRENT_SOURCE_DIR}/..)
set(PROCESS_LIBS sel4runtime sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug)

# Every program is compiled with these, and scripts/check_c.py --compile uses them on the host.
# The headers of the seL4 libraries do not pass, so they count as system headers.
file(STRINGS ${SANDBOX}/warnings.txt WARNINGS REGEX "^-")

function(use_warnings target)
  target_compile_options(${target} PRIVATE ${WARNINGS})
  foreach(library ${ARGN})
    target_include_directories(
      ${target} SYSTEM PRIVATE $<TARGET_PROPERTY:${library},INTERFACE_INCLUDE_DIRECTORIES>)
  endforeach()
endfunction()

# The benchmark image for P1 needs a monitor with higher limits. Its sources are the
# normal ones with these constants replaced, so that nothing here can change the monitor
# of the other images. limits.txt lists them for the results.
set(MONITOR_PLATFORM ${SANDBOX}/monitor/src/platform_sel4.c)
set(LIMITS ${CMAKE_BINARY_DIR}/limits)
file(REMOVE_RECURSE ${LIMITS})
file(WRITE ${LIMITS}/limits.txt "")
function(raise_limit source copy name value)
  if(EXISTS ${LIMITS}/${copy})
    file(READ ${LIMITS}/${copy} text)
  else()
    file(READ ${SANDBOX}/${source} text)
  endif()
  string(REGEX MATCHALL "#define ${name} [0-9]+" found "${text}")
  list(LENGTH found count)
  if(NOT count EQUAL 1)
    message(FATAL_ERROR "${source} defines ${name} ${count} times, not once")
  endif()
  string(REPLACE "${found}" "#define ${name} ${value}" text "${text}")
  file(WRITE ${LIMITS}/${copy} "${text}")
  file(APPEND ${LIMITS}/limits.txt "${name}=${value}\n")
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS ${SANDBOX}/${source})
endfunction()
if(AGENTIC_BENCHMARK STREQUAL "revoke")
  raise_limit(monitor/include/agentic/core.h include/agentic/core.h AGENTIC_MAX_SLOTS 256)
  raise_limit(monitor/include/agentic/core.h include/agentic/core.h AGENTIC_MAX_BADGE 2047)
  raise_limit(tools/include/agentic/tool.h include/agentic/tool.h AGENTIC_TOOL_CLIENT_BITS 11)
  raise_limit(system/include/agentic/system.h include/agentic/system.h CSPACE_BITS 10)
  raise_limit(monitor/src/platform_sel4.c platform_sel4.c MAX_FREE_SLOTS 1024)
  set(MONITOR_PLATFORM ${LIMITS}/platform_sel4.c)
  include_directories(${LIMITS}/include) # searched before the originals
endif()

# A kernel that does not print has no debug output, so every program needs this.
set(CONSOLE "")
if(AGENTIC_KERNEL STREQUAL "verified")
  set(CONSOLE ${CMAKE_CURRENT_SOURCE_DIR}/src/console.c)
endif()

function(add_process name)
  add_executable(${name} ${ARGN} ${CONSOLE})
  target_include_directories(${name} PRIVATE ${SANDBOX}/monitor/include ${SANDBOX}/tools/include
                                             ${CMAKE_CURRENT_SOURCE_DIR}/include)
  target_link_libraries(${name} ${PROCESS_LIBS})
  use_warnings(${name} ${PROCESS_LIBS})
endfunction()

# The scenario image (evaluation/sel4) and the agent image have the same monitor. Only the
# description of the system and the other domains differ.
option(AGENTIC_SCENARIOS "Build the image that runs evaluation scenarios" OFF)
option(AGENTIC_AGENT "Build the image in which a language model drives the agent" OFF)
option(AGENTIC_TEST_SEED "Take the random numbers from the image, for QEMU (random/src/test_seed.h)" OFF)
if(AGENTIC_TEST_SEED)
  add_compile_definitions(AGENTIC_TEST_SEED)
endif()
if((AGENTIC_SCENARIOS OR AGENTIC_BENCHMARK) AND NOT AGENTIC_CAPDL)
  message(FATAL_ERROR "the scenario and benchmark images need AGENTIC_CAPDL. If this build directory is from before they did, run `make clean`")
endif()
set(TOOL_RUNTIME ${SANDBOX}/tools/common/main.c ${SANDBOX}/tools/common/dispatch.c)

# The networked tools share the client side of the link to the network domain. The sources that
# each has of its own are different in the agent image, where they use TLS.
set(NETWORKED_TOOLS llm-inference web-fetch email)
set(SHARED_llm-inference "")
set(SHARED_web-fetch address.c)
set(SHARED_email message.c)
function(add_networked_process tool)
  list(TRANSFORM ARGN PREPEND ${SANDBOX}/tools/${tool}/ OUTPUT_VARIABLE sources)
  list(TRANSFORM SHARED_${tool} PREPEND ${SANDBOX}/tools/${tool}/ OUTPUT_VARIABLE shared)
  add_process(${tool} ${sources} ${shared} ${SANDBOX}/network/src/remote.c ${TOOL_RUNTIME})
endfunction()

if(AGENTIC_BENCHMARK)
  set(BENCHMARK ${SANDBOX}/../benchmarks/sandbox/sel4)
  if(AGENTIC_BENCHMARK STREQUAL "revoke")
    set(DRIVER ${BENCHMARK}/revoke.c)
  elseif(AGENTIC_BENCHMARK STREQUAL "tool-call")
    set(DRIVER ${BENCHMARK}/call.c)
  else()
    message(FATAL_ERROR "AGENTIC_BENCHMARK must be revoke or tool-call")
  endif()
  # forget.c answers one more request, and passes the others on.
  set_source_files_properties(${SANDBOX}/monitor/src/serve.c
                              PROPERTIES COMPILE_DEFINITIONS agentic_dispatch=bench_dispatch)
  list(APPEND PROCESS_LIBS sel4bench)
  add_process(driver ${BENCHMARK}/driver.c ${DRIVER})
  add_process(client ${BENCHMARK}/client.c)
  add_process(tool ${BENCHMARK}/tool.c ${TOOL_RUNTIME})
elseif(AGENTIC_AGENT)
  set(BOOT src/boot_agent.c)
  add_process(supervisor-task ${SANDBOX}/supervisor/src/task.c)
  add_process(agent-loop ${SANDBOX}/agent/src/task.c ${SANDBOX}/agent/src/loop.c
              ${SANDBOX}/agent/src/plan.c)
  # This image reaches servers outside over TLS, and the scenario image a test tool.
  set(TLS ${SANDBOX}/tools/tls)
  include(tls.cmake)
  add_networked_process(llm-inference provider.c request.c json.c ../tls/http.c)
  add_networked_process(web-fetch fetch.c ../tls/http.c)
  add_networked_process(email smtp.c)
  foreach(tool ${NETWORKED_TOOLS})
    target_sources(${tool} PRIVATE ${TLS}/outside.c ${TLS}/tls.c ${TLS}/writer.c
                                   ${SANDBOX}/tools/common/stream.c)
    target_link_libraries(${tool} tls)
    target_link_options(${tool} PRIVATE -Wl,--gc-sections) # the library has much more
    use_warnings(${tool} tls)
  endforeach()
  # lwIP, with only the parts that the network domain uses (network/lwip/lwipopts.h).
  set(LWIP ${SEL4_WORKSPACE}/projects/lwip/src)
  set(LWIP_SOURCES ${LWIP}/netif/slipif.c)
  foreach(source def dns inet_chksum init ip mem memp netif pbuf tcp tcp_in tcp_out timeouts udp ipv4/ip4
                 ipv4/ip4_addr)
    list(APPEND LWIP_SOURCES ${LWIP}/core/${source}.c)
  endforeach()
  add_library(ip_stack STATIC EXCLUDE_FROM_ALL ${LWIP_SOURCES})
  target_include_directories(ip_stack PUBLIC ${LWIP}/include ${SANDBOX}/network/lwip)
  target_link_libraries(ip_stack muslc)
  add_process(network ${SANDBOX}/network/src/network.c ${SANDBOX}/network/src/stack.c
              ${SANDBOX}/network/src/relay.c ${SANDBOX}/tools/common/stream.c)
  target_link_libraries(network ip_stack)
  use_warnings(network ip_stack)
  add_process(clock ${SANDBOX}/clock/src/clock.c)
  add_process(random ${SANDBOX}/random/src/random.c)
  add_process(sanitiser ${SANDBOX}/tools/sanitiser/tool.c ${TOOL_RUNTIME})
  set(images "")
  foreach(program supervisor-task agent-loop ${NETWORKED_TOOLS} sanitiser network clock random)
    list(APPEND images "$<TARGET_FILE:${program}>")
  endforeach()
elseif(AGENTIC_SCENARIOS)
  set(SCENARIO ${SANDBOX}/../evaluation/sel4)
  add_process(driver ${SCENARIO}/driver.c)
  add_process(domain ${SCENARIO}/domain.c)
  add_process(tool ${SCENARIO}/tool.c ${TOOL_RUNTIME})
  # The project's own servers, for the scenarios that name them.
  foreach(tool sanitiser file-store credential-store code-exec)
    add_process(${tool} ${SANDBOX}/tools/${tool}/tool.c ${TOOL_RUNTIME})
  endforeach()
  foreach(tool ${NETWORKED_TOOLS})
    add_networked_process(${tool} tool.c)
  endforeach()
else()
  set(BOOT src/boot.c)
  add_process(supervisor ${SANDBOX}/supervisor/src/main.c)
  add_process(agent ${SANDBOX}/agent/src/main.c)

  foreach(tool file-store sanitiser credential-store code-exec)
    add_process(${tool} ${SANDBOX}/tools/${tool}/tool.c ${TOOL_RUNTIME})
  endforeach()
  set(images
      "$<TARGET_FILE:supervisor>;$<TARGET_FILE:agent>;$<TARGET_FILE:file-store>;$<TARGET_FILE:sanitiser>;$<TARGET_FILE:credential-store>;$<TARGET_FILE:code-exec>"
  )
endif()

# An image that prints who holds what, instead of starting (agentic/snapshot.h).
if(AGENTIC_SNAPSHOT)
  set(SNAPSHOT src/snapshot.c)
endif()

if(AGENTIC_CAPDL)
  set(ROOT_TASK capdl-loader)
  include(capdl/capdl.cmake)
else()
  set(ROOT_TASK monitor)
  include(cpio)
  MakeCPIO(archive.o "${images}")

  add_executable(
    monitor archive.o ${BOOT} ${CONSOLE} ${SNAPSHOT} src/loader.c ${SANDBOX}/monitor/src/core.c ${SANDBOX}/monitor/src/serve.c
            ${MONITOR_PLATFORM})
  target_include_directories(monitor PRIVATE ${SANDBOX}/monitor/include ${SANDBOX}/tools/include
                                             ${CMAKE_CURRENT_SOURCE_DIR}/include)
  set(MONITOR_LIBS sel4 muslc utils sel4muslcsys sel4platsupport sel4utils sel4debug sel4allocman)
  target_link_libraries(monitor ${MONITOR_LIBS})
  use_warnings(monitor ${MONITOR_LIBS})
endif()
if(AGENTIC_SNAPSHOT)
  target_compile_definitions(monitor PRIVATE AGENTIC_SNAPSHOT)
endif()
if(AGENTIC_PLATFORM STREQUAL "bcm2711")
  set(PADDING ${CMAKE_CURRENT_SOURCE_DIR}/pad_bcm2711.ld)
  target_link_options(${ROOT_TASK} PRIVATE -Wl,-T,${PADDING})
  set_property(TARGET ${ROOT_TASK} APPEND PROPERTY LINK_DEPENDS ${PADDING})
endif()

include(rootserver)
DeclareRootserver(${ROOT_TASK})

configure_file(check_texts.py ${CMAKE_BINARY_DIR}/check COPYONLY)
if(AGENTIC_PLATFORM STREQUAL "bcm2711")
  # The seL4 build system has no QEMU settings for the Raspberry Pi 4.
  file(READ simulate_bcm2711.py simulate)
  string(REPLACE "monitor-image" "${ROOT_TASK}-image" simulate "${simulate}")
  file(WRITE ${CMAKE_BINARY_DIR}/simulate "${simulate}")
else()
  include(simulation)
  GenerateSimulateScript()
endif()

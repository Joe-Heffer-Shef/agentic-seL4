# Mbed TLS as the library `tls`, for llm-inference. It has the settings in
# tools/llm-inference/{tls,crypto}_config.h, which leave out what the server does not use.
# Set INFERENCE to that directory first.

set(MBEDTLS ${SEL4_WORKSPACE}/projects/mbedtls)
set(TF_PSA ${MBEDTLS}/tf-psa-crypto)

# The repositories lack some files, which their scripts generate.
set(GENERATED ${CMAKE_BINARY_DIR}/mbedtls)
file(MAKE_DIRECTORY ${GENERATED})
function(generate directory script)
  execute_process(COMMAND python3 ${directory}/scripts/${script} ${GENERATED}
                  WORKING_DIRECTORY ${directory} RESULT_VARIABLE failed)
  if(failed)
    message(FATAL_ERROR "${script} failed")
  endif()
endfunction()
generate(${TF_PSA} generate_driver_wrappers.py)
generate(${TF_PSA} generate_config_checks.py)
generate(${MBEDTLS} generate_config_checks.py)

file(GLOB TLS_SOURCES ${MBEDTLS}/library/*.c ${GENERATED}/*.c)
foreach(directory core dispatch extras platform utilities drivers/builtin/src)
  file(GLOB sources ${TF_PSA}/${directory}/*.c)
  list(APPEND TLS_SOURCES ${sources})
endforeach()

add_library(tls STATIC EXCLUDE_FROM_ALL ${TLS_SOURCES})
target_include_directories(tls PUBLIC ${INFERENCE} ${MBEDTLS}/include ${TF_PSA}/include
                                      ${TF_PSA}/drivers/builtin/include)
target_include_directories(tls PRIVATE ${GENERATED} ${MBEDTLS}/library)
foreach(directory core dispatch extras platform utilities drivers/builtin/src
                  drivers/everest/include drivers/p256-m)
  target_include_directories(tls PRIVATE ${TF_PSA}/${directory})
endforeach()
target_compile_definitions(tls PUBLIC MBEDTLS_CONFIG_FILE="tls_config.h"
                                      TF_PSA_CRYPTO_CONFIG_FILE="crypto_config.h")
# Optimised in a debug image too, or the handshake is slow. Mbed TLS includes GCC's arm_neon.h if
# this macro is there, and the seL4 build has none of GCC's headers.
target_compile_options(tls PRIVATE -O2 -ffunction-sections -fdata-sections -U__ARM_NEON -w)
target_link_libraries(tls muslc)

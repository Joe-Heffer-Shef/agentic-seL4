/*
 * What the TLS part needs of Mbed TLS: a client for TLS 1.3 that checks certificates. There is no
 * older version of TLS and no resumed session.
 */

#ifndef TLS_CONFIG_H
#define TLS_CONFIG_H

#define MBEDTLS_SSL_CLI_C
#define MBEDTLS_SSL_TLS_C
#define MBEDTLS_SSL_PROTO_TLS1_3
#define MBEDTLS_SSL_TLS1_3_KEY_EXCHANGE_MODE_EPHEMERAL_ENABLED
#define MBEDTLS_SSL_KEEP_PEER_CERTIFICATE
#define MBEDTLS_SSL_SERVER_NAME_INDICATION
#define MBEDTLS_X509_USE_C
#define MBEDTLS_X509_CRT_PARSE_C

/* A provider may send records of the full length. */
#define MBEDTLS_SSL_IN_CONTENT_LEN 16384
#define MBEDTLS_SSL_OUT_CONTENT_LEN 4096
#define MBEDTLS_X509_RSASSA_PSS_SUPPORT

#endif /* TLS_CONFIG_H */

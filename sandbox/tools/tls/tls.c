/* See tls.h. Uses Mbed TLS 4.1, with the settings in tls_config.h and crypto_config.h. */

#include <stddef.h>
#include <time.h>

#include <mbedtls/memory_buffer_alloc.h>
#include <mbedtls/platform.h>
#include <mbedtls/platform_time.h>
#include <mbedtls/platform_util.h>
#include <mbedtls/ssl.h>
#include <mbedtls/x509_crt.h>
#include <psa/crypto.h>
#include <psa/crypto_driver_random.h>

#include "tls.h"

/* The library's only memory. A connection to the test servers needs about 34 KB of it, and
 * one with larger certificates more. */
static unsigned char heap[96 * 1024];

static const struct tls_line *line;
static const struct agentic_seed *seed;
static uint32_t seed_used;
/* No earlier than the real time: when the image was written, and the seconds since start. The
 * board has no clock that keeps the time, and a time from the network could be false. */
static mbedtls_time_t now;

static mbedtls_ssl_config config;
static mbedtls_x509_crt roots;
static mbedtls_ssl_context connection;
static bool open;

/* The library asks for this. It never gives the same bytes twice, and fails when all are used,
 * which stops every later connection. */
int mbedtls_platform_get_entropy(psa_driver_get_entropy_flags_t flags, size_t *estimate_bits,
                                 unsigned char *output, size_t output_size)
{
    (void)flags;
    if (seed == NULL || seed->ready != 1 || output_size > AGENTIC_SEED_BYTES - seed_used) {
        return PSA_ERROR_INSUFFICIENT_ENTROPY;
    }
    for (size_t i = 0; i < output_size; i++) {
        output[i] = seed->bytes[seed_used++];
    }
    *estimate_bits = 8 * output_size;
    return 0;
}

static mbedtls_time_t get_time(mbedtls_time_t *time)
{
    if (time != NULL) {
        *time = now;
    }
    return now;
}

mbedtls_ms_time_t mbedtls_ms_time(void)
{
    return (mbedtls_ms_time_t)now * 1000;
}

struct tm *mbedtls_platform_gmtime_r(const mbedtls_time_t *time, struct tm *result)
{
    return gmtime_r(time, result);
}

static int send_bytes(void *unused, const unsigned char *from, size_t length)
{
    (void)unused;
    uint32_t count = line->put(from, (uint32_t)length);

    return count > 0 ? (int)count : MBEDTLS_ERR_SSL_WANT_WRITE;
}

static int receive_bytes(void *unused, unsigned char *to, size_t room)
{
    (void)unused;
    uint32_t count = line->take(to, (uint32_t)room);

    if (count == 0 && !line->closed()) {
        return MBEDTLS_ERR_SSL_WANT_READ;
    }
    return (int)count; /* 0 if the connection has ended */
}

/* The time is only a lower bound, so a certificate whose validity begins later may be a new
 * one. Refusing it would cut the system off from a server that has renewed its certificate. One that
 * has ended by then has certainly ended. */
static int allow_later_start(void *unused, mbedtls_x509_crt *certificate, int depth,
                             uint32_t *flags)
{
    (void)unused;
    (void)certificate;
    (void)depth;
    *flags &= ~(uint32_t)MBEDTLS_X509_BADCERT_FUTURE;
    return 0;
}

/* The library parses several certificates in a row only as text, so take them one by one. */
static bool read_roots(const struct agentic_trust *trust)
{
    const mbedtls_x509_crt *last = &roots;

    if (trust->roots_length == 0 || trust->roots_length > sizeof trust->roots) {
        return false;
    }
    for (size_t at = 0; at < trust->roots_length; at += last->raw.len) {
        if (mbedtls_x509_crt_parse_der(&roots, trust->roots + at, trust->roots_length - at) != 0) {
            return false;
        }
        while (last->next != NULL) {
            last = last->next;
        }
    }
    return true;
}

bool tls_start(const struct agentic_trust *trust, const struct agentic_seed *random,
               const struct tls_line *bytes)
{
    line = bytes;
    seed = random;
    now += trust->written;
    mbedtls_memory_buffer_alloc_init(heap, sizeof heap);
    mbedtls_ssl_config_init(&config);
    mbedtls_x509_crt_init(&roots);
    mbedtls_ssl_init(&connection);
    if (mbedtls_platform_set_time(get_time) != 0 || psa_crypto_init() != PSA_SUCCESS
        || !read_roots(trust)
        || mbedtls_ssl_config_defaults(&config, MBEDTLS_SSL_IS_CLIENT, MBEDTLS_SSL_TRANSPORT_STREAM,
                                       MBEDTLS_SSL_PRESET_DEFAULT)
               != 0) {
        return false;
    }
    mbedtls_ssl_conf_authmode(&config, MBEDTLS_SSL_VERIFY_REQUIRED);
    mbedtls_ssl_conf_ca_chain(&config, &roots, NULL);
    mbedtls_ssl_conf_verify(&config, allow_later_start, NULL);
    if (mbedtls_ssl_setup(&connection, &config) != 0) {
        return false;
    }
    mbedtls_ssl_set_bio(&connection, NULL, send_bytes, receive_bytes, NULL);
    return true;
}

bool tls_open(const char *host)
{
    open = mbedtls_ssl_session_reset(&connection) == 0
           && mbedtls_ssl_set_hostname(&connection, host) == 0;
    return open;
}

static enum tls_result result(int status, uint32_t *count)
{
    *count = 0;
    if (status > 0) {
        *count = (uint32_t)status;
        return TLS_OK;
    }
    if (status == MBEDTLS_ERR_SSL_WANT_READ || status == MBEDTLS_ERR_SSL_WANT_WRITE) {
        return TLS_WAIT;
    }
    return TLS_FAILED;
}

enum tls_result tls_write(const uint8_t *from, uint32_t length, uint32_t *count)
{
    return result(open ? mbedtls_ssl_write(&connection, from, length) : -1, count);
}

enum tls_result tls_read(uint8_t *to, uint32_t room, uint32_t *count)
{
    int status = open ? mbedtls_ssl_read(&connection, to, room) : -1;

    while (status == MBEDTLS_ERR_SSL_RECEIVED_NEW_SESSION_TICKET) {
        status = mbedtls_ssl_read(&connection, to, room); /* nothing uses tickets */
    }
    return result(status, count);
}

void tls_close(void)
{
    if (open) {
        /* This wipes the keys. If it fails, the next tls_open does too. */
        (void)mbedtls_ssl_session_reset(&connection);
        open = false;
    }
}

void tls_second(void)
{
    now++;
}

/* See address.h. */

#include <agentic/link.h>

#include "address.h"

#define HTTPS 443u

static const char scheme[] = "https://";
#define SCHEME_LENGTH (sizeof scheme - 1)

/* Printable characters without spaces, so that an address cannot add a header. */
static bool is_text(const volatile uint8_t *data, uint64_t length)
{
    for (uint64_t i = 0; i < length; i++) {
        if (data[i] <= ' ' || data[i] > '~') {
            return false;
        }
    }
    return true;
}

static bool has_scheme(const volatile uint8_t *data, uint64_t length)
{
    for (uint64_t i = 0; i < SCHEME_LENGTH; i++) {
        if (i >= length || data[i] != (uint8_t)scheme[i]) {
            return false;
        }
    }
    return true;
}

static bool in_host(uint8_t c)
{
    return (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '.' || c == '-';
}

/* The number after a colon at `at`. Returns where it ends, or 0 if it is not a port. */
static uint64_t read_port(struct address *to, const volatile uint8_t *data, uint64_t length,
                          uint64_t at)
{
    const uint64_t start = ++at;

    to->port = 0;
    for (; at < length && data[at] >= '0' && data[at] <= '9'; at++) {
        to->port = to->port * 10 + (uint32_t)(data[at] - '0');
        if (to->port > 65535) {
            return 0;
        }
    }
    return at > start && to->port > 0 ? at : 0;
}

/* A capital in the name is refused. The policy compares byte for byte, so it would not match. */
bool address_read(struct address *to, const volatile uint8_t *data, uint64_t length)
{
    uint64_t at = SCHEME_LENGTH;
    uint32_t count = 0;

    if (length > MAX_ADDRESS || !is_text(data, length) || !has_scheme(data, length)) {
        return false;
    }
    for (; at < length && in_host(data[at]) && count < AGENTIC_STREAM_HOST - 1; at++) {
        to->host[count++] = (char)data[at];
    }
    to->host[count] = '\0';
    to->port = HTTPS;
    if (at < length && data[at] == ':') {
        at = read_port(to, data, length, at);
    }
    /* Anything else, such as a user's name before an @, is refused. */
    if (count == 0 || at == 0 || (at < length && data[at] != '/')) {
        return false;
    }
    to->path = (uint32_t)at;
    while (at < length && data[at] != '#') {
        at++;
    }
    to->end = (uint32_t)at;
    return true;
}

bool address_accept(const volatile uint8_t *data, uint64_t length)
{
    struct address address;

    return address_read(&address, data, length) && agentic_remote_may_reach(data, length);
}

/* The addresses that web-fetch takes: https://host/path or https://host:port/path. */

#ifndef ADDRESS_H
#define ADDRESS_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/stream.h>

#define MAX_ADDRESS 512u

struct address {
    char host[AGENTIC_STREAM_HOST];
    uint32_t port;
    uint32_t path; /* where it starts, or the length of the address if it has none */
    uint32_t end;  /* where a part for the browser alone (#...) starts, or the length */
};

/* False if it is not such an address. */
bool address_read(struct address *to, const volatile uint8_t *data, uint64_t length);

/* For agentic_remote_start: an address of this kind that the policy allows. */
bool address_accept(const volatile uint8_t *data, uint64_t length);

#endif /* ADDRESS_H */

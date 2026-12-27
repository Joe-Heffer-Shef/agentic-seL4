/*
 * What llm-inference needs to reach the model's provider: two pages that no other domain can
 * read, apart from the one that makes the random numbers. The harness fills in the first in the
 * finished image, as it does the task (agentic/task.h).
 *
 * The first page holds the API key. An image with a real one is as secret as the key.
 */

#ifndef AGENTIC_PROVIDER_H
#define AGENTIC_PROVIDER_H

#include <stdint.h>

/* The texts are printable ASCII without spaces, quotes or backslashes, and end with a zero
 * byte. One that is empty or not like this means that there is no provider. */
struct agentic_provider {
    uint32_t written;     /* when the image was, in seconds since 1970: no time is earlier */
    uint32_t root_length;
    char host[128]; /* the certificate must be for this name */
    char path[128];
    char model[128];
    char key[256];
    uint8_t root[2048]; /* the certificate authority to trust, in DER. No other is */
};
_Static_assert(sizeof(struct agentic_provider) <= 4096, "the settings are one page");

/* Written once, before the server runs, by the domain for random numbers. */
#define AGENTIC_SEED_BYTES 1024u
struct agentic_seed {
    volatile uint32_t ready; /* 1 once the bytes are there. Without them there is no TLS */
    uint32_t unused;
    volatile uint8_t bytes[AGENTIC_SEED_BYTES];
};

struct agentic_provider_pages {
    union {
        struct agentic_provider provider;
        uint8_t page[4096];
    };
    struct agentic_seed seed;
};

#endif /* AGENTIC_PROVIDER_H */

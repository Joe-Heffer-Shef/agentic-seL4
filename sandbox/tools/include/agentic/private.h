/*
 * The two private pages of a tool server that reaches the outside over TLS. No other domain can
 * read the first, and only the one that makes the random numbers can write the second. The
 * harness fills in the first in the finished image, as it does the task (agentic/task.h).
 *
 * The first page of llm-inference holds the API key and that of email the password of the mail
 * account. An image with real ones is as secret as they are.
 */

#ifndef AGENTIC_PRIVATE_H
#define AGENTIC_PRIVATE_H

#include <stdint.h>

/* Whom a server trusts to say who is who. Each server has its own list, so that an authority which
 * is good enough for a web page is not enough to get a prompt. */
struct agentic_trust {
    uint32_t written;      /* when the image was, in seconds since 1970: no time is earlier */
    uint32_t roots_length; /* 0 means that the server cannot reach anything */
    uint8_t roots[3072];   /* the certificates of the authorities, in DER, one after another */
};

/* The texts are printable ASCII without spaces, quotes or backslashes, and end with a zero
 * byte. One that is empty or not like this makes the settings invalid. */
struct agentic_provider { /* for llm-inference */
    struct agentic_trust trust;
    char host[128]; /* the certificate must be for this name */
    char path[128];
    char model[128];
    char key[256];
};

struct agentic_mail { /* for email */
    struct agentic_trust trust;
    char host[128];
    char user[128];
    char password[128];
    char sender[128]; /* the address that the messages come from */
};

/* Written once, before the server runs, by the domain for random numbers. */
#define AGENTIC_SEED_BYTES 1024u
struct agentic_seed {
    volatile uint32_t ready; /* 1 once the bytes are there. Without them there is no TLS */
    uint32_t unused;
    volatile uint8_t bytes[AGENTIC_SEED_BYTES];
};

struct agentic_private_pages {
    union {
        struct agentic_trust trust; /* all that web-fetch has */
        struct agentic_provider provider;
        struct agentic_mail mail;
        uint8_t page[4096];
    };
    struct agentic_seed seed;
};
_Static_assert(sizeof(struct agentic_provider) <= 4096, "the settings are one page");
_Static_assert(sizeof(struct agentic_mail) <= 4096, "the settings are one page");

#endif /* AGENTIC_PRIVATE_H */

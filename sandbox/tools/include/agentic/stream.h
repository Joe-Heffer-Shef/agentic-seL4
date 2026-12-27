/*
 * A stream of bytes in each direction over the two pages of a link (agentic/link.h), for a
 * tool server that keeps a connection of its own through the network domain. Each side
 * writes one page and only reads the other.
 *
 * The server starts a connection: it sets `connection` to 0, clears the counts, says whom to
 * connect to, and then writes a number that it has not used before. The network domain clears its
 * own page and copies the number. To end the connection the server sets the number to 0. Each side
 * signals the other after it has put or taken bytes.
 */

#ifndef AGENTIC_STREAM_H
#define AGENTIC_STREAM_H

#include <stdbool.h>
#include <stdint.h>

/* A power of two, so that the counts can pass 2^32. */
#define AGENTIC_STREAM_DATA 2048u
#define AGENTIC_STREAM_HOST 256u

struct agentic_stream_page {
    volatile uint32_t connection; /* 0 if there is none */
    volatile uint32_t closed;     /* the network domain's only: no more bytes will come */
    volatile uint32_t put;        /* how many bytes the writer of this page has put in `data` */
    volatile uint32_t taken;      /* how many it has taken from the other page */
    volatile uint32_t port;       /* the server's only, as is the next */
    volatile char host[AGENTIC_STREAM_HOST]; /* a name, which ends with a zero byte */
    uint8_t unused[1772];
    volatile uint8_t data[AGENTIC_STREAM_DATA];
};
_Static_assert(sizeof(struct agentic_stream_page) == 4096, "a stream page is one page");

/* Begin a connection with this number in one's own page, or end it with 0. */
void agentic_stream_begin(struct agentic_stream_page *mine, uint32_t connection);
/* For a tool server: begin a connection to this port of `host`. */
void agentic_stream_call(struct agentic_stream_page *mine, uint32_t connection,
                         const char host[AGENTIC_STREAM_HOST], uint32_t port);
/* Put as many bytes as there is room for. Returns how many. */
uint32_t agentic_stream_put(struct agentic_stream_page *mine,
                            const struct agentic_stream_page *theirs, const uint8_t *from,
                            uint32_t length);
/* Copy the next bytes without taking them. Returns how many, 0 if the other side is at another
 * connection or its counts make no sense. */
uint32_t agentic_stream_peek(const struct agentic_stream_page *mine,
                             const struct agentic_stream_page *theirs, uint8_t *to, uint32_t room);
/* Take bytes that agentic_stream_peek has returned. */
void agentic_stream_taken(struct agentic_stream_page *mine, uint32_t length);

#endif /* AGENTIC_STREAM_H */

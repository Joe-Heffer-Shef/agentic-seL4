/*
 * What the three networked tools share in the agent image: a TLS connection of its own for each
 * request, through the network domain, which sees only encrypted bytes.
 *
 * sandbox/network/src/remote.c holds the client's call. It leaves the request in a page and waits
 * for an answer in another. In the scenario image a test tool is behind those pages. Here they are
 * private, and outside.c is behind them. It moves the bytes, and the tool knows the protocol.
 */

#ifndef OUTSIDE_H
#define OUTSIDE_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/link.h>
#include <agentic/private.h>
#include <agentic/stream.h>
#include <agentic/tool.h>

/* One request. The tool fills it in. */
struct outside_call {
    char host[AGENTIC_STREAM_HOST]; /* whom to connect to. The certificate must be for this name */
    uint32_t port;
    const uint8_t *send; /* the next bytes to send, which have to last */
    uint32_t send_length;
    uint8_t answer[AGENTIC_LINK_DATA]; /* for the client */
    uint32_t answer_length;
    /* The request may have been carried out, though no answer says so. */
    bool unsure;
};

enum outside_state { OUTSIDE_MORE, OUTSIDE_DONE, OUTSIDE_FAILED };

/* What a tool does for outside.c. */
struct outside_protocol {
    /* Are the tool's settings complete? If not, every request fails. */
    bool (*valid)(const struct agentic_private_pages *pages);
    /* Fill in `call` for this request, whose first bytes to send may be none. False if that is
     * not possible. */
    bool (*begin)(struct outside_call *call, const uint8_t *request, uint32_t length);
    /* The next byte from outside. The tool may put new bytes in `send`, and none may come before
     * they have been sent. */
    enum outside_state (*take)(struct outside_call *call, uint8_t byte);
    /* The call is over. Leave nothing secret in memory. */
    void (*wipe)(void);
};

/* The functions of struct agentic_tool. `accept` is as in agentic_remote_start. */
void outside_handle(const struct outside_protocol *protocol, agentic_remote_accept_t accept,
                    uint64_t badge, uint64_t length, struct agentic_tool_reply *reply);
bool outside_abort(uint64_t badge);
void outside_wake(void);
void outside_tick(void);

#endif /* OUTSIDE_H */

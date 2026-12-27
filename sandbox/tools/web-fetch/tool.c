/*
 * web-fetch: HTTP GET requests, sent through the network domain. fetch.c is the version for the
 * agent image, which does this over TLS. This is the plain one, for the scenarios.
 *
 * The argument of a request is the length of the address in the client's buffer. The
 * page replaces it. The address has to be one that the policy allows. Untrusted, and an external
 * sink: even an address carries data out.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

#include "address.h"

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    agentic_remote_start(badge, arg, address_accept, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "web-fetch",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = agentic_remote_abort,
    .wake = agentic_remote_wake,
    .tick = agentic_remote_tick,
};

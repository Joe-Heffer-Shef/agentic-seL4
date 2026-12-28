/*
 * email: Outbound messages, sent through the network domain. smtp.c is the version for the agent
 * image, which has a mail account outside. This is the plain one, for the scenarios.
 *
 * The argument of a request is the length of the message in the client's buffer (message.h). The
 * recipient has to be one that the policy allows. Untrusted, and an external sink.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

#include "message.h"

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    agentic_remote_start(badge, arg, message_accept, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "email",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = agentic_remote_abort,
    .wake = agentic_remote_wake,
    .tick = agentic_remote_tick,
};

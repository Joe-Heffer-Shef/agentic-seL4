/*
 * Compiled by nobody: only the proofs in this directory read this file. It stands for every tool
 * server, so that a proof about sandbox/tools/common/dispatch.c holds for all of them. What the
 * three functions do is not known.
 */

#include <agentic/tool.h>

void any_handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply);
bool any_drain(uint64_t badge);
bool any_abort(uint64_t badge);

const struct agentic_tool any_tool = {
    AGENTIC_TOOL_NAME("any"), any_handle, any_drain, any_abort,
};

#include "../../sandbox/tools/common/dispatch.c"

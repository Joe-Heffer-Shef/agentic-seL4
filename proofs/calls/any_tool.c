/*
 * Compiled by nobody: only the proofs in this directory read this file. It stands for every tool
 * server, so that a proof about sandbox/tools/common/dispatch.c and main.c holds for all of them. What
 * the tool's own functions do is not known.
 */

#include <agentic/link.h>
#include <agentic/tool.h>
#include <sel4/sel4.h>

void any_handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply);
bool any_drain(uint64_t badge);
bool any_abort(uint64_t badge);
void any_signal(uint64_t which);

/* AutoCorres2 cannot take a body that we give it for a function without arguments and result. */
void any_wake(void)
{
    any_signal(0);
}

void any_tick(void)
{
    any_signal(1);
}

const struct agentic_tool agentic_this_tool = {
    AGENTIC_TOOL_NAME("any"), any_handle, any_drain, any_abort, any_wake, any_tick,
};

/* Two calls that the monitor does not make, so sandbox/tests/kernel/sel4/sel4.h lacks them. */
void seL4_Send(seL4_CPtr dest, seL4_MessageInfo_t info);
seL4_Error seL4_CNode_SaveCaller(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth);

#include "../../sandbox/tools/common/dispatch.c"
#include "../../sandbox/tools/common/main.c"

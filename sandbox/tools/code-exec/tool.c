/*
 * code-exec: Runs code that the agent wrote.
 *
 * Self-contained, zero-allocation C11. The language is described in interpreter.c.
 *
 * Untrusted. Its domain holds no capabilities beyond its endpoint, reply CNode,
 * mailbox, and per-client buffers.
 */

#include <agentic/code_exec.h>
#include <agentic/tool.h>

#include "interpreter.h"

#define MAX_HELD_EXEC 4u

struct held_exec {
    bool active;
    uint64_t badge;
    size_t len;
    uint8_t code[AGENTIC_EXEC_MAX_CODE];
};

static struct held_exec held_pool[MAX_HELD_EXEC];

static void release(struct held_exec *h)
{
    agentic_tool_wipe(h->code, h->len);
    h->len = 0;
    h->badge = 0;
    h->active = false;
}

static void handle_run(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    uint8_t code[AGENTIC_EXEC_MAX_CODE];

    if (agentic_tool_take(badge, code, len)) {
        *reply = interpreter_run(badge, code, len);
        agentic_tool_wipe(code, len);
    }
}

static void handle_run_wait(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    if (!agentic_tool_has_buffer(badge)) {
        return;
    }
    reply->status = AGENTIC_TOOL_FAILED; /* unless there is room to hold it */
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        struct held_exec *h = &held_pool[i];
        if (!h->active && agentic_tool_take(badge, h->code, len)) {
            h->badge = badge;
            h->len = len;
            h->active = true;
            reply->status = AGENTIC_TOOL_HELD;
            return;
        }
    }
}

static void handle_step(struct agentic_tool_reply *reply)
{
    uint64_t executed = 0;

    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        struct held_exec *h = &held_pool[i];
        if (!h->active) {
            continue;
        }
        if (agentic_tool_holds(h->badge)) {
            struct agentic_tool_reply result = interpreter_run(h->badge, h->code, h->len);
            agentic_tool_answer(h->badge, result);
            executed++;
        }
        release(h);
    }
    reply->status = AGENTIC_TOOL_OK;
    reply->value = executed;
}

static void handle_waiting(struct agentic_tool_reply *reply)
{
    reply->status = AGENTIC_TOOL_OK;
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        reply->value += held_pool[i].active;
    }
}

/* The status stays `refused` unless a request is carried out. */
static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_EXEC_OP_BITS) - 1u);
    uint64_t len = arg >> AGENTIC_EXEC_OP_BITS;
    bool valid_length = len != 0 && len <= AGENTIC_EXEC_MAX_CODE;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_EXEC_RUN && valid_length) {
        handle_run(badge, len, reply);
    } else if (op == AGENTIC_EXEC_RUN_WAIT && valid_length) {
        handle_run_wait(badge, len, reply);
    } else if (op == AGENTIC_EXEC_STEP) {
        handle_step(reply);
    } else if (op == AGENTIC_EXEC_WAITING) {
        handle_waiting(reply);
    }
}

static bool drain(uint64_t badge)
{
    (void)badge;
    return true;
}

static bool abort_client(uint64_t badge)
{
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        if (held_pool[i].active && held_pool[i].badge == badge) {
            release(&held_pool[i]);
        }
    }
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = AGENTIC_TOOL_NAME("code-exec"),
    .handle = handle,
    .drain = drain,
    .abort = abort_client,
};

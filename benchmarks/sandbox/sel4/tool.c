/*
 * tool: a server that does as little as possible, on the runtime that every tool uses
 * (sandbox/tools/common), so that what is measured is the way to it and back.
 */

#include <agentic/tool.h>

#include "bench.h"

static uint64_t queue[BENCH_MESSAGES]; /* the badge of each message kept, or 0 */
static uint64_t message[AGENTIC_TOOL_BUF_SIZE / sizeof(uint64_t)];

static bool keep(uint64_t badge)
{
    for (int i = 0; i < BENCH_MESSAGES; i++) {
        if (queue[i] == 0) {
            queue[i] = badge;
            return true;
        }
    }
    return false;
}

/* What a revocation has to clear: messages kept, and words in the client's buffer. */
static bool count_left(uint64_t *left)
{
    bool ok = agentic_tool_take(BENCH_BADGE_CLIENT, (uint8_t *)message, sizeof message);

    *left = 0;
    for (int i = 0; i < BENCH_MESSAGES; i++) {
        *left += queue[i] != 0;
    }
    for (size_t i = 0; i < sizeof message / sizeof message[0]; i++) {
        *left += message[i] != 0;
    }
    return ok;
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    bool ok = false;

    if (arg == BENCH_TOOL_NOTHING) {
        ok = true;
    } else if (arg == BENCH_TOOL_TAKE) {
        ok = agentic_tool_take(badge, (uint8_t *)message, sizeof message);
    } else if (arg == BENCH_TOOL_QUEUE) {
        ok = keep(badge);
    } else if (arg == BENCH_TOOL_LEFT && badge == BENCH_BADGE_DRIVER) {
        ok = count_left(&reply->value);
    }
    reply->status = ok ? AGENTIC_TOOL_OK : AGENTIC_TOOL_REFUSED;
}

static bool drain(uint64_t badge)
{
    for (int i = 0; i < BENCH_MESSAGES; i++) {
        if (queue[i] == badge) {
            queue[i] = 0;
        }
    }
    return true;
}

/* No call is ever held. */
static bool abort_calls(uint64_t badge)
{
    (void)badge;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "tool",
    .handle = handle,
    .drain = drain,
    .abort = abort_calls,
};

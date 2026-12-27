/*
 * P1, revocation latency: the time from the supervisor's request to the monitor's
 * reply, for a grant of a tool with a number of other live grants.
 *
 * Without shared state there is one request, which revokes the client's `call` and
 * `write` on the tool. With it, the client also has a buffer that it shares with the
 * tool and has filled, and the tool has queued messages from it. Two requests then
 * take away all that the client has: the tool, whose revocation drops the messages,
 * and the buffer, whose revocation wipes it. The sample covers both, from the first
 * request to the last reply.
 *
 * Runs with and without shared state alternate, so that a slow change affects both.
 */

#include <agentic/core.h> /* the limit that decides where a grant for `send` goes */

#include "bench.h"

#define OUTBOUND ((seL4_Word)(AGENTIC_RIGHT_CALL | AGENTIC_RIGHT_WRITE))
#define MEMORY ((seL4_Word)(AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE))

static const seL4_Word other_grants[] = {0, 10, 100, 1000};
#define SIZES (sizeof other_grants / sizeof other_grants[0])

static uint64_t samples[2][BENCH_RUNS];
static seL4_Word others; /* live grants besides the client's */

/* What has to be left to clear, or not to be. */
static void check_left(seL4_Word want)
{
    seL4_Word left = bench_ask_tool(BENCH_TOOL_LEFT);
    bench_check(left == want, "state", left);
}

/* One request, which is all that is timed. */
static inline seL4_Word revoke(seL4_Word slot)
{
    seL4_SetMR(0, BENCH_PD_CLIENT);
    seL4_SetMR(1, slot);
    (void)seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(AGENTIC_OP_REVOKE, 0, 0, 2));
    return seL4_GetMR(0);
}

static uint64_t run(bool shared, bool look)
{
    const seL4_Word badge = shared ? BENCH_BADGE_CLIENT : BENCH_BADGE_ALONE;
    seL4_Word buffer = 0, status = AGENTIC_OK;
    uint64_t start, end;

    if (shared) {
        buffer = bench_ask_monitor(AGENTIC_OP_GRANT, BENCH_PD_CLIENT, BENCH_BUFFER, MEMORY, 0);
    }
    seL4_Word tool =
        bench_ask_monitor(AGENTIC_OP_MINT, BENCH_PD_CLIENT, BENCH_TOOL, OUTBOUND, badge);
    if (shared) {
        (void)bench_tell(BENCH_PD_CLIENT, BENCH_DO_FILL, SLOT_GRANT(0) + AGENTIC_MAX_SLOTS + tool,
                         BENCH_MESSAGES);
    }
    if (look) {
        /* Not before a run that counts: it would bring the server into the caches. */
        check_left(shared ? BENCH_FILLED : 0);
    }

    start = sel4bench_get_cycle_count();
    status = revoke(tool);
    if (shared) {
        status |= revoke(buffer);
    }
    end = sel4bench_get_cycle_count();

    bench_check(status == AGENTIC_OK, "revoke", status);
    check_left(0);
    (void)bench_ask_monitor(BENCH_FORGET, BENCH_PD_CLIENT, BENCH_TOOL, badge, 0);
    return end - start;
}

/* Grant n belongs to other domain n mod BENCH_OTHERS, as its grant n / BENCH_OTHERS + 1. */
static void add_others(seL4_Word want)
{
    for (; others < want; others++) {
        seL4_Word slot = bench_ask_monitor(AGENTIC_OP_MINT, BENCH_PD_OTHER + others % BENCH_OTHERS,
                                           BENCH_TOOL, OUTBOUND, BENCH_BADGE_OTHER + others);
        bench_check(slot == others / BENCH_OTHERS + 1, "slot", slot);
    }
}

/* Every other grant has to have survived the revocations. */
static void check_others(void)
{
    for (seL4_Word n = 0; n < others; n++) {
        agentic_pd_id_t pd = (agentic_pd_id_t)(BENCH_PD_OTHER + n % BENCH_OTHERS);
        seL4_Word status = bench_tell(pd, BENCH_DO_CALL, SLOT_GRANT(n / BENCH_OTHERS + 1), 0);
        bench_check(status == AGENTIC_TOOL_OK, "other", n);
    }
}

static void measure(void)
{
    for (int i = -BENCH_WARM_UP; i < BENCH_RUNS; i++) {
        for (int shared = 0; shared < 2; shared++) {
            uint64_t cycles = run(shared != 0, i < 0);
            if (i >= 0) {
                samples[shared][i] = cycles;
            }
        }
    }
}

int main(void)
{
    bench_start("revoke");
    for (seL4_Word size = 0; size < SIZES; size++) {
        add_others(other_grants[size]);
        measure();
        check_others();
        for (seL4_Word shared = 0; shared < 2; shared++) {
            bench_print_case(others, shared, samples[shared]);
        }
    }
    bench_finish();
    return 0;
}

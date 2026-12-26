/*
 * client: a domain that uses the tool, as an agent would. It has no authority besides
 * its grants, a place to report to and the processor's cycle counter.
 */

#include "bench.h"

static seL4_Word message[AGENTIC_TOOL_BUF_SIZE / sizeof(seL4_Word)];
static uint64_t samples[2][BENCH_RUNS]; /* without and with a full buffer */
static seL4_Word number;                /* of the last request */

static seL4_MessageInfo_t request(seL4_Word what)
{
    seL4_SetMR(0, what);
    seL4_SetMR(1, ++number);
    return seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2);
}

static void fill_buffer(void)
{
    volatile seL4_Word *buffer = (volatile seL4_Word *)BUFFER_VADDR;

    for (seL4_Word i = 0; i < AGENTIC_TOOL_BUF_SIZE / sizeof(seL4_Word); i++) {
        buffer[i] = message[i];
    }
}

/* Returns the kernel's error if the capability is gone, and otherwise the tool's. */
static seL4_Word call(seL4_CPtr slot, seL4_Word what)
{
    seL4_Word error = seL4_MessageInfo_get_label(seL4_Call(slot, request(what)));

    return error != 0 ? CALL_REFUSED_BY_KERNEL + error : seL4_GetMR(0);
}

/* A call with a message includes writing it to the buffer, and the tool reads it all. */
static uint64_t timed_call(seL4_CPtr slot, bool large, seL4_Word *failed)
{
    uint64_t start = sel4bench_get_cycle_count();
    if (large) {
        fill_buffer();
    }
    seL4_Word status = call(slot, large ? BENCH_TOOL_TAKE : BENCH_TOOL_NOTHING);
    uint64_t end = sel4bench_get_cycle_count();

    *failed += status != AGENTIC_TOOL_OK;
    return end - start;
}

static seL4_Word measure(seL4_CPtr slot)
{
    seL4_Word failed = 0;

    for (int i = -BENCH_WARM_UP; i < BENCH_RUNS; i++) {
        for (int large = 0; large < 2; large++) {
            uint64_t cycles = timed_call(slot, large != 0, &failed);
            if (i >= 0) {
                samples[large][i] = cycles;
            }
        }
    }
    return failed;
}

int main(void)
{
    for (seL4_Word i = 0; i < AGENTIC_TOOL_BUF_SIZE / sizeof(seL4_Word); i++) {
        message[i] = i + 1; /* never 0, which is what a wipe leaves */
    }
    for (;;) {
        seL4_Word command = seL4_MessageInfo_get_label(seL4_Recv(SLOT_COMMANDS, NULL));
        seL4_Word a = seL4_GetMR(0), b = seL4_GetMR(1), result = 0, length = 1;

        if (command == BENCH_DO_FILL) {
            fill_buffer();
            for (seL4_Word i = 0; i < b; i++) {
                seL4_Send(a, request(BENCH_TOOL_QUEUE));
            }
        } else if (command == BENCH_DO_CALL) {
            result = call(a, BENCH_TOOL_NOTHING);
        } else if (command == BENCH_DO_MEASURE) {
            result = measure(a);
        }
        seL4_SetMR(0, result);
        if (command == BENCH_DO_REPORT && a < 2 && b + BENCH_BLOCK <= BENCH_RUNS) {
            length = BENCH_BLOCK;
            for (int i = 0; i < BENCH_BLOCK; i++) {
                seL4_SetMR(i, samples[a][b + (seL4_Word)i]);
            }
        }
        seL4_Send(SLOT_REPORTS, seL4_MessageInfo_new(command, 0, 0, length));
    }
}

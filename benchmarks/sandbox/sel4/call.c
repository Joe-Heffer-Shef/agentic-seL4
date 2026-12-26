/*
 * P2, round-trip time of a call to a tool that returns at once. The client takes the
 * samples (client.c), since the time that matters is the agent's.
 */

#include "bench.h"

static uint64_t samples[BENCH_RUNS];

int main(void)
{
    bench_start("tool-call");
    (void)bench_ask_monitor(AGENTIC_OP_GRANT, BENCH_PD_CLIENT, BENCH_BUFFER,
                            AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE, 0);
    seL4_Word slot = bench_ask_monitor(AGENTIC_OP_MINT, BENCH_PD_CLIENT, BENCH_TOOL,
                                       AGENTIC_RIGHT_CALL, BENCH_BADGE_CLIENT);
    seL4_Word failed = bench_tell(BENCH_PD_CLIENT, BENCH_DO_MEASURE, SLOT_GRANT(slot), 0);
    bench_check(failed == 0, "call", failed);
    for (seL4_Word large = 0; large < 2; large++) {
        for (seL4_Word i = 0; i < BENCH_RUNS; i += BENCH_BLOCK) {
            (void)bench_tell(BENCH_PD_CLIENT, BENCH_DO_REPORT, large, i);
            for (int j = 0; j < BENCH_BLOCK; j++) {
                samples[i + (seL4_Word)j] = seL4_GetMR(j);
            }
        }
        bench_print_case(large != 0 ? AGENTIC_TOOL_BUF_SIZE : 0, 0, samples);
    }
    bench_finish();
    return 0;
}

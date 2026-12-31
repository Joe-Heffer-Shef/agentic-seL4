/*
 * What both drivers share: the check on the cycle counter, requests to the other
 * domains, and output on the console. Nothing here runs while a sample is taken.
 */

#include <agentic/console.h>

#include "bench.h"

static uint64_t timer_ticks(void)
{
    uint64_t ticks;
    __asm__ volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(ticks));
    return ticks;
}

static uint64_t timer_frequency(void)
{
    uint64_t hertz;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(hertz));
    return hertz;
}

void bench_check(bool ok, const char *what, seL4_Word number)
{
    if (ok) {
        return;
    }
    bench_puts("failed ");
    bench_puts(what);
    bench_put(' ');
    bench_put_number(number, 10);
    bench_put('\n');
    for (;;) {
        (void)seL4_Recv(SLOT_REPORTS, NULL);
    }
}

/* Print the cycles and timer ticks that pass during a tenth of a second. */
static void compare_clocks(uint64_t hertz, bool in_kernel)
{
    uint64_t first_tick = timer_ticks(), first_cycle = sel4bench_get_cycle_count();
    uint64_t ticks = 0;

    while (ticks < hertz / 10) {
        for (int i = 0; i < 100; i++) {
            if (in_kernel) {
                seL4_Yield(); /* returns at once: no other domain here has this priority */
            } else {
                __asm__ volatile("nop");
            }
        }
        ticks = timer_ticks() - first_tick;
    }
    bench_put(' ');
    bench_put_number(sel4bench_get_cycle_count() - first_cycle, 10);
    bench_put(' ');
    bench_put_number(ticks, 10);
}

/* The kernel runs at EL2, where the counter stands still unless it is told otherwise,
 * and a revocation would then seem almost free. The timer never stops, so the host
 * compares the two in both loops. */
static void print_clock(void)
{
    uint64_t hertz = timer_frequency();

    bench_puts("clock ");
    bench_put_number(hertz, 10);
    compare_clocks(hertz, false);
    compare_clocks(hertz, true);
    bench_put('\n');
}

/* Returns the reply's value: the slot, for an operation that gives one. */
seL4_Word bench_ask_monitor(seL4_Word op, seL4_Word a, seL4_Word b, seL4_Word c, seL4_Word d)
{
    seL4_Word count = op == AGENTIC_OP_MINT ? 4 : op == AGENTIC_OP_REVOKE ? 2 : 3;

    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_SetMR(2, c);
    seL4_SetMR(3, d);
    (void)seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(op, 0, 0, count));
    bench_check(seL4_GetMR(0) == AGENTIC_OK, "monitor", op * 100 + seL4_GetMR(0));
    return seL4_GetMR(1);
}

/* Give a command to a domain and wait for its report, which stays in the message
 * registers. Returns the first. */
seL4_Word bench_tell(agentic_pd_id_t pd, seL4_Word command, seL4_Word a, seL4_Word b)
{
    seL4_Word badge;

    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, 2));
    (void)seL4_Recv(SLOT_REPORTS, &badge);
    /* Anything else is a fault, in this domain or another. */
    bench_check(badge == BADGE_REPORT(pd), "fault", badge);
    return seL4_GetMR(0);
}

seL4_Word bench_ask_tool(seL4_Word request)
{
    static seL4_Word number;

    seL4_SetMR(0, request);
    seL4_SetMR(1, ++number);
    (void)seL4_Call(BENCH_SLOT_TOOL, seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2));
    bench_check(seL4_GetMR(0) == AGENTIC_TOOL_OK, "tool", seL4_GetMR(0));
    return seL4_GetMR(3);
}

void bench_print_case(seL4_Word first, seL4_Word second, const uint64_t *samples)
{
    uint64_t sum = 0;

    for (int i = 0; i < BENCH_RUNS; i++) {
        sum += samples[i];
    }
    bench_puts("case ");
    bench_put_number(first, 10);
    bench_put(' ');
    bench_put_number(second, 10);
    bench_put(' ');
    bench_put_number(BENCH_RUNS, 10);
    bench_put(' ');
    bench_put_number(sum, 10);
    for (int i = 0; i < BENCH_RUNS; i++) {
        bench_put(i % 10 == 0 ? '\n' : ' ');
        bench_put_number(samples[i], 16);
    }
    bench_put('\n');
}

void bench_start(const char *name)
{
    agentic_console_open(CONSOLE_VADDR);
    sel4bench_init();
    bench_puts("bench ");
    bench_puts(name);
    bench_put('\n');
    print_clock();
}

void bench_finish(void)
{
    bench_puts("done\n");
    for (;;) {
        (void)seL4_Recv(SLOT_REPORTS, NULL);
    }
}

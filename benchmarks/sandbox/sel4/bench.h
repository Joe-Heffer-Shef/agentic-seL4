/*
 * What the parts of the benchmark image share: the system, the commands and the lines
 * that it prints. benchmarks/sandbox/run_sel4.py reads those lines and repeats the
 * numbers; benchmarks/tests/test_run_sel4.py compares them.
 *
 * There are two images with the same forget.c, client.c and tool.c, and one description
 * (sandbox/system/capdl/benchmark.py). One has revoke.c as
 * its driver, for P1, and a monitor with higher limits. The other has call.c, for P2,
 * and the normal limits.
 *
 * Output, in decimal unless it says otherwise:
 *
 *   bench <name>
 *   clock <timer's frequency> <cycles> <ticks> <cycles> <ticks>
 *         over a loop in user mode, then over one that is mostly kernel calls
 *   case <first parameter> <second parameter> <samples> <sum>
 *         then the samples, in hexadecimal and several to a line
 *   failed <what> <number>
 *   done
 */

#ifndef BENCH_H
#define BENCH_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

#include <sel4/sel4.h>
#include <sel4bench/sel4bench.h>

#include <agentic/system.h>
#include <agentic/tool.h>

#define BENCH_RUNS 1000
#define BENCH_WARM_UP 100 /* runs before them, not reported */

/* Domains: one that measures, in the supervisor's place, the client whose grant is
 * revoked, others that hold the rest of the grants, and the tool's server. */
#define BENCH_OTHERS 4
enum {
    BENCH_PD_DRIVER,
    BENCH_PD_CLIENT,
    BENCH_PD_OTHER,
    BENCH_PD_TOOL = BENCH_PD_OTHER + BENCH_OTHERS,
    BENCH_PD_COUNT
};
enum { BENCH_TOOL, BENCH_BUFFER, BENCH_OBJECT_COUNT };

/* Badges for the tool. The client's selects the server's only buffer, and the monitor
 * issues it only while the client has that buffer. The others select none. */
#define BENCH_BADGE_CLIENT 1u
#define BENCH_BADGE_ALONE 64u /* the client's, when it has no buffer */
#define BENCH_BADGE_OTHER 65u /* and up */
#define BENCH_BADGE_DRIVER (AGENTIC_TOOL_CLIENTS - 1u)

/* A request to the monitor that only this image answers: holder, tool, badge. It
 * forgets the holder's revoked grants and that the badge was used, so that every run
 * starts from the same state and none uses the limits up. */
#define BENCH_FORGET 100u

/* The driver's CSpace, besides what system.h gives every domain. */
#define BENCH_SLOT_TOOL 11

/* Commands to a client. Reports have the same label, and the result in the first
 * register. */
enum {
    BENCH_DO_FILL = 1, /* first slot for send, messages -> 0. Also fills the buffer */
    BENCH_DO_CALL,     /* slot for call -> the tool's status                        */
    BENCH_DO_MEASURE,  /* slot for call -> calls that failed                        */
    BENCH_DO_REPORT,   /* case, first sample -> BENCH_BLOCK samples                 */
};
#define BENCH_BLOCK 100

/* Requests to the tool. Its answer is in `value`. */
enum {
    BENCH_TOOL_NOTHING = 1, /* answer at once                              */
    BENCH_TOOL_TAKE,        /* copy the client's whole buffer, then answer */
    BENCH_TOOL_QUEUE,       /* keep the message                            */
    BENCH_TOOL_LEFT,        /* driver: messages kept + words that are not 0 in the buffer */
};
#define BENCH_MESSAGES 8 /* queued by the client before its grant is revoked */

/* What a run in revoke.c leaves for the revocation to clear, as BENCH_TOOL_LEFT
 * counts it. */
#define BENCH_FILLED (BENCH_MESSAGES + AGENTIC_TOOL_BUF_SIZE / sizeof(seL4_Word))

/* Output goes to the console. A Raspberry Pi 4 has the pins of one serial port on its header
 * unless it is told otherwise, and seL4's boot loader needs that to be the console. */
static inline void bench_put(char c)
{
    (void)putchar(c);
}

static inline void bench_puts(const char *text)
{
    while (*text != '\0') {
        bench_put(*text++);
    }
}

static inline void bench_put_number(seL4_Word n, seL4_Word base)
{
    char digits[20];
    int length = 0;

    do {
        digits[length++] = "0123456789abcdef"[n % base];
        n /= base;
    } while (n != 0);
    while (length > 0) {
        bench_put(digits[--length]);
    }
}

/* In driver.c, for revoke.c and call.c. A failure is printed, and stops the driver. */
void bench_check(bool ok, const char *what, seL4_Word number);
seL4_Word bench_ask_monitor(seL4_Word op, seL4_Word a, seL4_Word b, seL4_Word c, seL4_Word d);
seL4_Word bench_tell(agentic_pd_id_t pd, seL4_Word command, seL4_Word a, seL4_Word b);
seL4_Word bench_ask_tool(seL4_Word request);
void bench_print_case(seL4_Word first, seL4_Word second, const uint64_t *samples);
void bench_start(const char *name); /* the first two lines of output */
void bench_finish(void);            /* the last. Does not return */

#endif /* BENCH_H */

/*
 * A protection domain that does as the supervisor tells it. The same program
 * plays the agent, the other clients and the file server. It is untrusted: it
 * has no more authority than the capabilities and mappings it is given, and it
 * makes no attempt to avoid faults.
 */

#include "harness.h"

#define SPIN_WARM_UP 1000

static void report(seL4_Word value)
{
    seL4_Word unused = 0;
    seL4_SendWithMRs(SLOT_REPORT, seL4_MessageInfo_new(REPORT_DONE, 0, 0, 1),
                     &value, &unused, &unused, &unused);
}

static void spin(volatile seL4_Word *page)
{
    for (seL4_Word n = 1;; n++) {
        page[n % (AGENTIC_PAGE_SIZE / sizeof(seL4_Word))] = n;
        if (n == SPIN_WARM_UP) {
            report(n);
        }
    }
}

void _start(void)
{
    for (;;) {
        seL4_Word badge, a, b, c, d;
        seL4_MessageInfo_t info = seL4_RecvWithMRs(SLOT_COMMAND, &badge, &a, &b, &c, &d);
        volatile seL4_Word *page = (volatile seL4_Word *)a;
        seL4_Word result = 0;

        switch (seL4_MessageInfo_get_label(info)) {
        case CMD_READ:
            result = *page;
            break;
        case CMD_WRITE:
            *page = b;
            break;
        case CMD_COUNT:
            for (seL4_Word i = 0; i < AGENTIC_PAGE_SIZE / sizeof(seL4_Word); i++) {
                result += page[i] != 0;
            }
            break;
        case CMD_SPIN:
            spin(page);
            break;
        case CMD_CALL:
            b = c = 0;
            info = seL4_CallWithMRs(a, seL4_MessageInfo_new(AGENTIC_OP_REVOKE, 0, 0, 2),
                                    &b, &c, &d, &d);
            result = seL4_MessageInfo_get_label(info);
            break;
        }
        report(result);
    }
}

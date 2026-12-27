/*
 * Who holds what, from the kernel's debug calls (agentic/snapshot.h).
 */

#include <stdbool.h>
#include <stdio.h>

#include <utils/util.h>

#include <sel4utils/sel4_zf_logif.h>

#include <agentic/snapshot.h>
#include <agentic/system.h>

/* The kernel's numbers for kinds of capability (cap_tag in structures_gen.h). */
#define ENDPOINT 4u
#define KINDS 32u

/* The kernel prints what it finds at the addresses 0, 1, 2 and so on. In a tool server's
 * CSpace, which reaches a second CNode, these are not slot numbers. Make them so. */
void agentic_snapshot_domain(const char *name, seL4_CPtr tcb, seL4_CPtr cnode, seL4_CPtr vspace)
{
    const seL4_Word guard = seL4_CNode_CapData_new(0, seL4_WordBits - CSPACE_BITS).words[0];
    int error = seL4_TCB_SetSpace(tcb, seL4_CapNull, cnode, guard, vspace, 0);
    ZF_LOGF_IFERR(error, "cannot change the CSpace of %s", name);
    printf("snapshot: domain %s\n", name);
}

void agentic_snapshot_domains(void)
{
    /* The kernel leaves out a thread with this name. It would stop at the monitor's
     * capabilities to pages that are not mapped. */
    seL4_DebugNameThread(seL4_CapInitThreadTCB, "rootserver");
    seL4_DebugSnapshot();
}

/* The kernel's debug calls do not tell the rights. This call is refused for a capability
 * that lacks one, and does nothing for one without a badge or without waiting senders. */
static bool has_every_right(seL4_CPtr slot)
{
    return seL4_CNode_CancelBadgedSends(seL4_CapInitThreadCNode, slot, seL4_WordBits)
           == seL4_NoError;
}

void agentic_snapshot_leftovers(seL4_Word slots)
{
    unsigned counts[KINDS] = {0};

    for (seL4_CPtr slot = 1; slot < slots; slot++) {
        const seL4_Uint32 kind = seL4_DebugCapIdentify(slot);
        ZF_LOGF_IF(kind >= KINDS, "a capability of kind %u", kind);
        counts[kind]++;
        if (kind == ENDPOINT && has_every_right(slot)) {
            printf("snapshot: every right left in slot 0x%lx\n", (unsigned long)slot);
        }
    }
    for (seL4_Uint32 kind = 1; kind < KINDS; kind++) {
        if (counts[kind] != 0) {
            printf("snapshot: left %u of kind %u\n", counts[kind], kind);
        }
    }
    printf("snapshot: end of leftovers\n");
}

void agentic_snapshot_self(seL4_Word slots)
{
    for (seL4_CPtr slot = 1; slot < slots; slot++) {
        seL4_Uint32 kind = seL4_DebugCapIdentify(slot);
        if (kind != 0) {
            printf("snapshot: monitor slot 0x%lx kind %u\n", (unsigned long)slot, kind);
            if (kind == ENDPOINT && has_every_right(slot)) {
                printf("snapshot: every right held in slot 0x%lx\n", (unsigned long)slot);
            }
        }
    }
    printf("snapshot: end\n");
    for (;;) {
        (void)seL4_TCB_Suspend(seL4_CapInitThreadTCB);
    }
}

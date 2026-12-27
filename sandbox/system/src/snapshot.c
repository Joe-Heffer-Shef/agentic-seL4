/*
 * Who holds what, from the kernel's debug calls (agentic/snapshot.h).
 */

#include <stdio.h>

#include <utils/util.h>

#include <sel4utils/sel4_zf_logif.h>

#include <agentic/snapshot.h>
#include <agentic/system.h>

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

void agentic_snapshot_self(seL4_Word slots)
{
    for (seL4_CPtr slot = 1; slot < slots; slot++) {
        seL4_Uint32 kind = seL4_DebugCapIdentify(slot);
        if (kind != 0) {
            printf("snapshot: monitor slot 0x%lx kind %u\n", (unsigned long)slot, kind);
        }
    }
    printf("snapshot: end\n");
    for (;;) {
        (void)seL4_TCB_Suspend(seL4_CapInitThreadTCB);
    }
}

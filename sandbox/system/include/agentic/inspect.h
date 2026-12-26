/*
 * Test equipment: how many slots of another domain's CSpace are full, as the kernel sees
 * it. It works on every kernel, unlike seL4_DebugCapIdentify, and does not rely on what
 * the domain says. It needs a capability to the domain's CNode, which gives full control
 * of it, so only the scripted supervisors of the test images may have one.
 */

#ifndef AGENTIC_INSPECT_H
#define AGENTIC_INSPECT_H

#include <sel4/sel4.h>

#include <agentic/system.h>

#define INSPECT_FAILED (~0ul)

/* Copy from slot 0, which the loader leaves empty, so nothing is ever copied. The kernel
 * looks at the destination first (decodeCNodeInvocation in kernel/src/object/cnode.c). */
static inline seL4_Word inspect_full_slots(seL4_CPtr cnode, seL4_Word first, seL4_Word last)
{
    seL4_Word full = 0;

    for (seL4_Word slot = first; slot <= last; slot++) {
        seL4_Error error =
            seL4_CNode_Copy(cnode, slot, CSPACE_BITS, cnode, 0, CSPACE_BITS, seL4_NoRights);
        if (error == seL4_DeleteFirst) {
            full++;
        } else if (error != seL4_FailedLookup) {
            return INSPECT_FAILED;
        }
    }
    return full;
}

#endif /* AGENTIC_INSPECT_H */

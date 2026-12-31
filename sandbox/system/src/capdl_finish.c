/*
 * The end of the capDL loader. It gives out copies and keeps the originals, and then
 * suspends itself, so nobody can use them again. seL4's integrity theorem counts them all
 * the same. It allows none to the scheduler's domains, and none with the grant right on an
 * endpoint that an untrusted domain uses.
 */

#include <utils/util.h>

#include <sel4utils/sel4_zf_logif.h>

#include <agentic/capdl_finish.h>
#include <agentic/serve.h>
#include <agentic/snapshot.h>

static void delete(seL4_CPtr slot)
{
    int error = seL4_CNode_Delete(seL4_CapInitThreadCNode, slot, seL4_WordBits);
    ZF_LOGF_IFERR(error, "cannot delete the capability in slot %lu", (unsigned long)slot);
}

void agentic_capdl_finish(const CDL_Model *spec, const seL4_CPtr *originals)
{
    for (CDL_ObjID id = 0; id < spec->num; id++) {
        if (spec->objects[id].type == CDL_Endpoint) {
            delete (originals[id]);
        }
    }
    delete (seL4_CapDomain);
#ifdef AGENTIC_SNAPSHOT
    /* Let the monitor print its list first. The supervisor has this lower priority too, so go
     * back up before printing, or its messages could split a line of this list. */
    int error = seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB,
                                     AGENTIC_PRIORITY_MONITOR - 1);
    ZF_LOGF_IFERR(error, "cannot wait for the monitor");
    error = seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB,
                                 AGENTIC_PRIORITY_MONITOR);
    ZF_LOGF_IFERR(error, "cannot go before the supervisor");
    printf("\n");
#endif
    agentic_snapshot_leftovers(BIT(CONFIG_ROOT_CNODE_SIZE_BITS));
}

/*
 * Checks, on the running kernel, the derivation rules the monitor's design
 * rests on:
 *
 *  - revoking a copy of a frame capability does not remove copies made from
 *    that copy. Only the original's revocation does, and it removes them all.
 *  - revoking a badged copy of an endpoint capability does remove copies made
 *    from it, and leaves the original.
 *
 * If a kernel upgrade changes either, the comment at the top of monitor.c and
 * the revocation section of docs/spec/sandbox.md need another look.
 */

#include <agentic/system.h>
#include "probe.h"

static bool copy_to(seL4_CPtr to, seL4_CPtr from)
{
    return seL4_CNode_Copy(seL4_CapInitThreadCNode, to, seL4_WordBits, seL4_CapInitThreadCNode,
                           from, seL4_WordBits, seL4_AllRights) == seL4_NoError;
}

static seL4_CPtr copy_of(seL4_CPtr cap)
{
    seL4_CPtr slot = boot_alloc_slot();
    boot_require(copy_to(slot, cap), "probe: copy capability");
    return slot;
}

static void revoke(seL4_CPtr cap)
{
    boot_require(seL4_CNode_Revoke(seL4_CapInitThreadCNode, cap, seL4_WordBits) == seL4_NoError,
                 "probe: revoke");
}

/* A slot holds a capability if it can be copied from. For an empty one the
 * kernel prints a debug message about the null capability. */
static bool present(seL4_CPtr slot)
{
    static seL4_CPtr scratch;
    if (!scratch) {
        scratch = boot_alloc_slot();
    }
    bool ok = copy_to(scratch, slot);
    seL4_CNode_Delete(seL4_CapInitThreadCNode, scratch, seL4_WordBits);
    return ok;
}

static void check(bool ok, const char *what)
{
    boot_print(ok ? "ok - kernel: " : "not ok - kernel: ");
    boot_print(what);
    boot_print("\n");
}

void probe_derivation(void)
{
    seL4_CPtr frame = boot_alloc_object(seL4_X86_4K, seL4_PageBits);
    seL4_CPtr copy = copy_of(frame);
    seL4_CPtr copy_of_copy = copy_of(copy);
    revoke(copy);
    check(present(copy_of_copy), "copy of a frame copy survives revoking that copy");
    revoke(frame);
    check(!present(copy) && !present(copy_of_copy) && present(frame),
          "revoking the original frame removes every copy");

    seL4_CPtr endpoint = boot_alloc_object(seL4_EndpointObject, 0);
    seL4_CPtr badged = boot_alloc_slot();
    boot_require(seL4_CNode_Mint(seL4_CapInitThreadCNode, badged, seL4_WordBits,
                                 seL4_CapInitThreadCNode, endpoint, seL4_WordBits,
                                 seL4_AllRights, 7) == seL4_NoError, "probe: mint");
    seL4_CPtr copy_of_badged = copy_of(badged);
    revoke(badged);
    check(!present(copy_of_badged) && present(badged) && present(endpoint),
          "revoking a badged endpoint removes the copies made from it");
}

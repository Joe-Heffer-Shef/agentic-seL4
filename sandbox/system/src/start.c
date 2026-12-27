/*
 * The monitor's start when the capDL loader has created the system. It holds what the
 * specification lists and nothing else, so there is nothing to create or to give up. No
 * domain has run yet: all of them are below the priority of this thread and the loader.
 */

#include <stdio.h>

#include <sel4/sel4.h>
#include <utils/util.h> /* sets the level of the log, so before what logs */

#include <sel4utils/sel4_zf_logif.h>
#include <sel4utils/util.h>
#include <utils/zf_log.h>
#include <utils/zf_log_if.h>

#include <agentic/console.h>
#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/snapshot.h>
#include <agentic/start.h>
#include <agentic/system.h>

static struct agentic_monitor monitor;

/* Whether the objects keep their labels. The unconstrained agent is measured without. */
static bool has_labels(void)
{
    return agentic_start.flags == 0
           || (*(const volatile uint64_t *)agentic_start.flags & agentic_start.no_labels) == 0;
}

/* What the core has to know. */
static void describe_system(void)
{
    const bool labels = has_labels();
    bool ok = true;

    agentic_init(&monitor);
    for (uint32_t pd = 0; pd < agentic_start.domain_count; pd++) {
        ok = agentic_add_pd(&monitor) && ok;
    }
    for (agentic_object_id_t id = 0; id < agentic_start.object_count; id++) {
        const struct agentic_start_object *o = &agentic_start.objects[id];
        ok = agentic_add_object(&monitor, o->kind, labels ? o->label : 0, o->clearance, o->server)
             && ok;
        if (o->badge_first != 0) {
            ok = agentic_set_badges(&monitor, id, o->badge_first, o->badge_last) && ok;
        }
    }
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");
}

/* Which capabilities the kernel calls are to use. */
static void name_capabilities(void)
{
    for (agentic_pd_id_t pd = 0; pd < agentic_start.domain_count; pd++) {
        const struct agentic_start_domain *d = &agentic_start.domains[pd];
        agentic_plat_set_tcb(pd, d->thread);
        if (d->cnode != seL4_CapNull) {
            agentic_plat_set_cspace(pd, d->cnode, CSPACE_BITS, SLOT_GRANT(0));
        }
    }
    for (agentic_object_id_t id = 0; id < agentic_start.object_count; id++) {
        const struct agentic_start_object *o = &agentic_start.objects[id];
        if (o->endpoint != seL4_CapNull) {
            agentic_plat_set_endpoint(id, o->endpoint, o->signal,
                                      (struct agentic_tool_mailbox *)o->box);
        }
        if (o->view != 0) {
            agentic_plat_set_buffer(id, (void *)o->view);
        }
        if (o->kind == AGENTIC_KIND_STORE) {
            agentic_plat_set_store(id);
        }
    }
    for (uint32_t i = 0; i < agentic_start.window_count; i++) {
        const struct agentic_start_window *w = &agentic_start.windows[i];
        agentic_plat_set_frame(w->object, w->domain, w->frame, w->vspace, w->vaddr);
    }
    for (uint32_t i = 0; i < agentic_start.grant_slot_count; i++) {
        agentic_plat_add_slot(agentic_start.first_grant_slot + i);
    }
}

/* How many slots of the monitor's CSpace are full. Copying from slot 0, which is empty,
 * never does anything, and the kernel looks at the destination first. */
static seL4_Word count_slots(void)
{
    seL4_Word full = 0;

    for (seL4_CPtr slot = 1; slot < agentic_start.slots; slot++) {
        seL4_Error error =
            seL4_CNode_Copy(seL4_CapInitThreadCNode, slot, seL4_WordBits, seL4_CapInitThreadCNode,
                            seL4_CapNull, seL4_WordBits, seL4_NoRights);
        ZF_LOGF_IF(error != seL4_DeleteFirst && error != seL4_FailedLookup,
                   "cannot look at slot %lu", (unsigned long)slot);
        full += error == seL4_DeleteFirst;
    }
    return full;
}

/* The core takes a server's mapping of its buffer as given (agentic_add_object). */
static void map_for_servers(void)
{
    for (uint32_t i = 0; i < agentic_start.window_count; i++) {
        const struct agentic_start_window *w = &agentic_start.windows[i];
        bool ok =
            !w->for_server
            || agentic_plat_map(w->domain, w->object, AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
        ZF_LOGF_IF(!ok, "cannot map a buffer for its server");
    }
}

/* The proofs about core.c start from a platform on which every domain can run and no
 * message has been sent (ready_plat in Agentic_C_Setup.thy). A domain that is still at its
 * entry point has not run, so it has sent nothing. This thread has the top priority, which
 * keeps this true until it waits for the first request. */
static void check_nothing_ran(void)
{
    for (agentic_pd_id_t pd = 0; pd < agentic_start.domain_count; pd++) {
        const struct agentic_start_domain *d = &agentic_start.domains[pd];
        seL4_UserContext regs = {0};

        /* The program counter comes first, on x86-64 and on AArch64. */
        int error = seL4_TCB_ReadRegisters(d->thread, false, 0, 1, &regs);
        ZF_LOGF_IFERR(error, "cannot read the registers of domain %u", pd);
        ZF_LOGF_IF(sel4utils_get_instruction_pointer(regs) != d->entry,
                   "domain %u is not ready to start", pd);
    }
}

int main(void)
{
    agentic_console_open(CONSOLE_VADDR);
    describe_system();
    name_capabilities();
    seL4_Word held = count_slots();
    ZF_LOGF_IF(held != agentic_start.held, "the monitor holds %lu capabilities, not %lu",
               (unsigned long)held, (unsigned long)agentic_start.held);
    agentic_snapshot_domains();
    agentic_snapshot_self(agentic_start.slots);
    map_for_servers();
    check_nothing_ran();
    printf("monitor: capabilities held: 0x%lx\n", (unsigned long)held);
    printf("monitor: ready\n");
    agentic_serve(&monitor, agentic_start.control);
    return 0;
}

/*
 * The capability monitor: grant and revoke for memory buffers.
 *
 * Follows docs/spec/sandbox.md and the reference model in sandbox/model.
 *
 * Domains receive a mapping, never the frame capability behind it. seL4 makes
 * every copy of a frame capability a child of the original, not of the
 * capability it was copied from, so a copy inside a domain's CSpace could be
 * copied again and would survive revocation of the grant it came from. With
 * the capability kept here, deleting it removes all access the grant gave.
 * sandbox/harness/probe.c checks this kernel behaviour at every boot.
 */

#include <agentic/system.h>
#include <stddef.h>

#define BUFFER_RIGHTS ((seL4_Word)(AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE))

struct pd {
    bool used;
    bool halted; /* clean-up failed: never resumed */
    seL4_CPtr tcb;
    seL4_CPtr vspace;
    agentic_label_t taint;
};

struct object {
    bool used;
    bool quarantined; /* clean-up failed: never granted again */
    seL4_CPtr frame;
    volatile seL4_Word *window;
    agentic_label_t label;
    agentic_label_t base_label; /* label when empty */
    agentic_label_t clearance;
};

struct grant {
    seL4_Word slot; /* 0 when this entry is free */
    bool stuck;     /* clean-up failed: kept so that the entry is not reused */
    struct pd *pd;
    struct object *object;
    seL4_Word rights;
    seL4_CPtr cap; /* fixed CSpace slot for this entry's frame capability */
};

static struct pd pds[AGENTIC_MAX_PDS];
static struct object objects[AGENTIC_MAX_OBJECTS];
static struct grant grants[AGENTIC_MAX_GRANTS];
static seL4_Word next_slot = 1;

static bool live(const struct grant *g)
{
    return g->slot != 0 && !g->stuck;
}

static bool admits(const struct object *o, agentic_label_t labels)
{
    return (labels & ~o->clearance) == 0;
}

static seL4_Word grant_address(const struct grant *g)
{
    return AGENTIC_PD_GRANT_ADDR + (seL4_Word)(g - grants) * AGENTIC_PAGE_SIZE;
}

/* ---- Revocation and clean-up -------------------------------------------- */

/*
 * The clean-up protocol of the specification. Steps 4 and 5 (drain queues,
 * abort calls) concern tool endpoints, which are not implemented yet.
 */
static bool revoke_grant(struct grant *g)
{
    struct pd *pd = g->pd;
    struct object *o = g->object;

    /* 1. Suspend the holder. */
    bool ok = seL4_TCB_Suspend(pd->tcb) == seL4_NoError;

    /* 2. Delete the capability, which also unmaps the buffer. Nothing can be
     *    derived from it, because it never leaves the monitor's CSpace. */
    ok = ok && seL4_CNode_Delete(seL4_CapInitThreadCNode, g->cap, seL4_WordBits) == seL4_NoError;
    if (!ok) {
        g->stuck = true;
        o->quarantined = true;
        pd->halted = true;
        return false;
    }
    g->slot = 0;

    /* 3. Wipe the buffer once no client has it mapped. */
    bool shared = false;
    for (int i = 0; i < AGENTIC_MAX_GRANTS; i++) {
        shared = shared || (grants[i].slot != 0 && grants[i].object == o);
    }
    if (!shared) {
        for (seL4_Word i = 0; i < AGENTIC_PAGE_SIZE / sizeof(seL4_Word); i++) {
            o->window[i] = 0;
        }
        o->label = o->base_label;
    }

    /* 6. Resume, unless an earlier clean-up left the holder halted. */
    if (!pd->halted && seL4_TCB_Resume(pd->tcb) != seL4_NoError) {
        pd->halted = true;
        return false;
    }
    return true;
}

/*
 * Let labels flow along every grant until nothing changes, cutting off writes
 * the new taint no longer permits. The monitor cannot see loads and stores, so
 * a holder that can read is taken to have read, and one that can write to have
 * written.
 */
static bool settle_labels(void)
{
    bool ok = true, changed;
    do {
        changed = false;
        for (int i = 0; i < AGENTIC_MAX_GRANTS; i++) {
            struct grant *g = &grants[i];
            if (!live(g)) {
                continue;
            }
            if (g->object->label & ~g->pd->taint) {
                g->pd->taint |= g->object->label;
                changed = true;
            }
            if (!(g->rights & AGENTIC_RIGHT_WRITE)) {
                continue;
            }
            if (!admits(g->object, g->pd->taint)) {
                ok = revoke_grant(g) && ok;
                changed = true;
            } else if (g->pd->taint & ~g->object->label) {
                g->object->label |= g->pd->taint;
                changed = true;
            }
        }
    } while (changed);
    return ok;
}

/* ---- Operations --------------------------------------------------------- */

static agentic_status_t grant(seL4_Word holder, seL4_Word object, seL4_Word rights,
                              seL4_Word *slot, seL4_Word *address)
{
    if (holder >= AGENTIC_MAX_PDS || !pds[holder].used) {
        return AGENTIC_NO_SUCH_HOLDER;
    }
    if (object >= AGENTIC_MAX_OBJECTS || !objects[object].used) {
        return AGENTIC_NO_SUCH_OBJECT;
    }
    /* x86 has no write-only mappings, so write needs read as well. */
    if ((rights & ~BUFFER_RIGHTS) || !(rights & AGENTIC_RIGHT_READ)) {
        return AGENTIC_BAD_RIGHTS;
    }
    struct pd *pd = &pds[holder];
    struct object *o = &objects[object];
    if (pd->halted || o->quarantined) {
        return AGENTIC_DENIED;
    }
    if ((rights & AGENTIC_RIGHT_WRITE) && !admits(o, pd->taint)) {
        return AGENTIC_DENIED;
    }

    struct grant *g = NULL;
    for (int i = 0; i < AGENTIC_MAX_GRANTS && !g; i++) {
        if (grants[i].slot == 0) {
            g = &grants[i];
        }
    }
    if (!g) {
        return AGENTIC_NO_RESOURCES;
    }

    /* Enter the grant in the table and settle the labels before mapping
     * anything: outbound access has to go before the data arrives. */
    g->slot = next_slot++;
    g->pd = pd;
    g->object = o;
    g->rights = rights;
    if (!settle_labels()) {
        if (live(g)) {
            revoke_grant(g);
        }
        return AGENTIC_CLEANUP_FAILED;
    }
    if (!live(g)) {
        return AGENTIC_DENIED;
    }

    seL4_CapRights_t frame_rights =
        (rights & AGENTIC_RIGHT_WRITE) ? seL4_ReadWrite : seL4_CanRead;
    seL4_Error err = seL4_CNode_Copy(seL4_CapInitThreadCNode, g->cap, seL4_WordBits,
                                     seL4_CapInitThreadCNode, o->frame, seL4_WordBits,
                                     frame_rights);
    if (err == seL4_NoError) {
        err = seL4_X86_Page_Map(g->cap, pd->vspace, grant_address(g), frame_rights,
                                seL4_X86_Default_VMAttributes);
    }
    if (err != seL4_NoError) {
        return revoke_grant(g) ? AGENTIC_NO_RESOURCES : AGENTIC_CLEANUP_FAILED;
    }
    *slot = g->slot;
    *address = grant_address(g);
    return AGENTIC_OK;
}

static agentic_status_t revoke(seL4_Word holder, seL4_Word slot)
{
    if (holder >= AGENTIC_MAX_PDS || !pds[holder].used) {
        return AGENTIC_NO_SUCH_HOLDER;
    }
    for (int i = 0; i < AGENTIC_MAX_GRANTS; i++) {
        struct grant *g = &grants[i];
        if (g->slot != 0 && g->slot == slot && g->pd == &pds[holder]) {
            return !g->stuck && revoke_grant(g) ? AGENTIC_OK : AGENTIC_CLEANUP_FAILED;
        }
    }
    return AGENTIC_NO_SUCH_SLOT;
}

/* ---- Set-up and request loop -------------------------------------------- */

void monitor_init(void)
{
    for (int i = 0; i < AGENTIC_MAX_GRANTS; i++) {
        grants[i].cap = boot_alloc_slot();
    }
}

void monitor_add_pd(agentic_pd_id_t id, const struct boot_pd *pd)
{
    boot_require(id < AGENTIC_MAX_PDS && !pds[id].used, "monitor: domain id");
    pds[id] = (struct pd) { .used = true, .tcb = pd->tcb, .vspace = pd->vspace };
}

void monitor_add_object(agentic_object_id_t id, seL4_CPtr frame, volatile seL4_Word *window,
                        agentic_label_t label, agentic_label_t clearance)
{
    boot_require(id < AGENTIC_MAX_OBJECTS && !objects[id].used, "monitor: object id");
    objects[id] = (struct object) {
        .used = true, .frame = frame, .window = window,
        .label = label, .base_label = label, .clearance = clearance,
    };
    boot_require(admits(&objects[id], label), "monitor: clearance must admit the label");
}

void monitor_serve(seL4_CPtr endpoint)
{
    seL4_Word badge, mr0, mr1, mr2, mr3;
    seL4_MessageInfo_t info = seL4_RecvWithMRs(endpoint, &badge, &mr0, &mr1, &mr2, &mr3);
    for (;;) {
        seL4_Word op = seL4_MessageInfo_get_label(info);
        seL4_Word length = seL4_MessageInfo_get_length(info);
        seL4_Word slot = 0, address = 0;
        agentic_status_t status = AGENTIC_BAD_REQUEST;

        if (op == AGENTIC_OP_GRANT && length == 3) {
            status = grant(mr0, mr1, mr2, &slot, &address);
        } else if (op == AGENTIC_OP_REVOKE && length == 2) {
            status = revoke(mr0, mr1);
        }

        mr0 = status;
        mr1 = slot;
        mr2 = address;
        mr3 = 0;
        info = seL4_ReplyRecvWithMRs(endpoint, seL4_MessageInfo_new(0, 0, 0, 3), &badge,
                                     &mr0, &mr1, &mr2, &mr3);
    }
}

/*
 * Host stand-in for seL4 itself, used by test_platform.py through ctypes. It implements
 * the calls in kernel/sel4/sel4.h as far as the monitor's start (start.c) and its kernel
 * calls (platform_sel4.c) rely on them: CSpaces, which capability was derived from which,
 * mappings of frames, and which threads run.
 *
 * The rules come from the pinned kernel: decodeCNodeInvocation and isMDBParentOf in
 * src/object/cnode.c, maskCapRights and updateCapData in src/object/objecttype.c, and
 * decodeX86FrameInvocation in src/arch/x86/kernel/vspace.c. Nothing here is a proof that
 * the kernel follows them. The QEMU tests run the real one.
 *
 * At the end is the small system that start.c is told to start.
 */

#include <stdlib.h>
#include <string.h>

#include <sel4/sel4.h>
#include <utils/util.h>

#include <agentic/serve.h>
#include <agentic/start.h>
#include <agentic/system.h>

enum type { EMPTY, ENDPOINT, NOTIFICATION, FRAME, VSPACE, CNODE, THREAD };
#define RIGHT_WRITE 1u
#define RIGHT_READ 2u
#define RIGHT_GRANT_REPLY 8u

/* The system: three domains that can be given access, and two tool servers. */
#define CLIENTS 3u
#define DOMAINS 5u
#define SERVER_A 3u
#define SERVER_B 4u
#define CSPACE_SLOTS 256u
#define FIRST_GRANT 64u
#define GRANT_SLOTS 12u /* few enough to run out */
#define ENTRY(domain) (0x400000u + 0x1000u * (domain))

enum {
    SCRATCH,
    PRIVATE,
    SHARED,
    VAULT,
    PEOPLE, /* the last object with a page */
    NET,
    INTERNAL,
    INBOX,
    CLEAN,
    OBJECTS
};
#define PAGES (PEOPLE + 1u)
#define TOOLS (OBJECTS - PAGES)
#define WINDOWS (2u + PAGES * CLIENTS) /* one for the server of each of the first two pages */

/* The monitor's CSpace, in this order after its own thread and CNode. */
#define THREAD_SLOT(domain) (3u + (domain))
#define VSPACE_SLOT(domain) (THREAD_SLOT(DOMAINS) + (domain))
#define CNODE_SLOT(domain) (VSPACE_SLOT(DOMAINS) + (domain))
#define ENDPOINT_SLOT(object) (CNODE_SLOT(CLIENTS) + (object) - PAGES)
#define SIGNAL_SLOT(object) (ENDPOINT_SLOT(OBJECTS) + (object) - PAGES)
#define FRAME_SLOT(window) (SIGNAL_SLOT(OBJECTS) + (window))
#define GRANT_SLOT(n) (FRAME_SLOT(WINDOWS) + (n))
#define MONITOR_SLOTS 128u
#define HELD (GRANT_SLOT(0) - 1u)

struct cap {
    enum type type;
    uint32_t object;
    seL4_Word badge;
    seL4_Word rights;
    bool revocable;     /* what is copied from it is its child */
    struct cap *parent; /* NULL for an original */
    seL4_CPtr vspace;   /* of a frame: where it is mapped, or 0 */
    seL4_Word vaddr;
    seL4_Word access;
    seL4_Word attributes;
};

static struct cap monitor_cspace[MONITOR_SLOTS];
static struct cap cspaces[CLIENTS][CSPACE_SLOTS];
static seL4_Word pages[PAGES][BIT(seL4_PageBits) / sizeof(seL4_Word)];
static struct agentic_tool_mailbox boxes[OBJECTS];
static bool stopped[DOMAINS];
static seL4_Word counters[DOMAINS]; /* where each domain's program is */
static seL4_Word priority = AGENTIC_PRIORITY_MONITOR;
static uint32_t agents_ran;         /* turns that were given to every domain */
static uint32_t calls;              /* that can fail, so far */
static uint32_t fail_first;         /* the first call that fails, or 0 */
static uint32_t fail_last;
static uint32_t fail_also;         /* one more call that fails, or 0 */
static bool can_stop;              /* suspending a thread never fails */
static struct agentic_monitor *monitor;

/* A tool server, which does one job at a time. */
static struct server {
    bool signalled;
    bool busy;
    uint32_t due; /* in this many turns */
    uint64_t number;
    uint64_t steps;
    uint64_t badge;
} servers[OBJECTS];
static uint32_t server_delay;
static bool server_refuses;
static bool waiting[OBJECTS][AGENTIC_MAX_BADGE + 1u];  /* a message that is not started */
static bool inflight[OBJECTS][AGENTIC_MAX_BADGE + 1u]; /* a call that is not answered */

void kernel_fatal(const char *format, ...)
{
    (void)format;
    /* The test runs whatever may end here in a process of its own. */
    _Exit(priority == AGENTIC_PRIORITY_MONITOR ? 3 : 4);
}

int kernel_print(const char *format, ...)
{
    (void)format;
    return 0;
}

static bool fails(void)
{
    calls++;
    return (fail_first != 0 && calls >= fail_first && calls <= fail_last)
           || (fail_also != 0 && calls == fail_also);
}

/* ------------------------------------------------------------------------
 * CSpaces
 * --------------------------------------------------------------------- */

static struct cap *own(seL4_CPtr slot, enum type type)
{
    return slot < MONITOR_SLOTS && monitor_cspace[slot].type == type ? &monitor_cspace[slot] : NULL;
}

static struct cap *find(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth)
{
    const struct cap *cnode = own(root, CNODE);

    if (cnode == NULL) {
        return NULL;
    }
    if (root == seL4_CapInitThreadCNode) {
        return depth == seL4_WordBits && index < MONITOR_SLOTS ? &monitor_cspace[index] : NULL;
    }
    return depth == CSPACE_BITS && index < CSPACE_SLOTS ? &cspaces[cnode->object][index] : NULL;
}

static bool descends(const struct cap *cap, const struct cap *from)
{
    for (const struct cap *c = cap->parent; c != NULL; c = c->parent) {
        if (c == from) {
            return true;
        }
    }
    return false;
}

/* Every slot there is, by number. */
static struct cap *any(uint32_t n)
{
    return n < MONITOR_SLOTS
               ? &monitor_cspace[n]
               : &cspaces[(n - MONITOR_SLOTS) / CSPACE_SLOTS][(n - MONITOR_SLOTS) % CSPACE_SLOTS];
}
#define ANY (MONITOR_SLOTS + CLIENTS * CSPACE_SLOTS)

static void delete(struct cap *cap)
{
    for (uint32_t n = 0; n < ANY; n++) {
        if (any(n)->type != EMPTY && any(n)->parent == cap) {
            any(n)->parent = cap->parent;
        }
    }
    *cap = (struct cap){0};
}

static seL4_Error derive(struct cap *to, struct cap *from, seL4_CapRights_t rights, seL4_Word badge)
{
    struct cap made;

    if (to == NULL) {
        return seL4_FailedLookup;
    }
    if (to->type != EMPTY) {
        return seL4_DeleteFirst;
    }
    if (from == NULL || from->type == EMPTY) {
        return seL4_FailedLookup;
    }
    made = *from;
    made.rights &= rights.words[0];
    if (badge != 0) {
        if ((from->type != ENDPOINT && from->type != NOTIFICATION) || from->badge != 0) {
            return seL4_IllegalOperation;
        }
        made.badge = badge;
    }
    made.revocable = made.badge != from->badge;
    made.parent = from->revocable ? from : from->parent;
    *to = made;
    return seL4_NoError;
}

seL4_Error seL4_CNode_Copy(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth, seL4_CPtr from_root,
                           seL4_Word from_index, seL4_Uint8 from_depth, seL4_CapRights_t rights)
{
    if (fails()) {
        return seL4_InvalidArgument;
    }
    return derive(find(root, index, depth), find(from_root, from_index, from_depth), rights, 0);
}

seL4_Error seL4_CNode_Mint(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth, seL4_CPtr from_root,
                           seL4_Word from_index, seL4_Uint8 from_depth, seL4_CapRights_t rights,
                           seL4_Word badge)
{
    if (fails()) {
        return seL4_InvalidArgument;
    }
    return derive(find(root, index, depth), find(from_root, from_index, from_depth), rights, badge);
}

seL4_Error seL4_CNode_Revoke(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth)
{
    const struct cap *cap = find(root, index, depth);

    if (fails() || cap == NULL) {
        return seL4_FailedLookup;
    }
    for (uint32_t n = 0; n < ANY; n++) {
        while (any(n)->type != EMPTY && descends(any(n), cap)) {
            delete (any(n));
        }
    }
    return seL4_NoError;
}

seL4_Error seL4_CNode_Delete(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth)
{
    struct cap *cap = find(root, index, depth);

    if (fails() || cap == NULL) {
        return seL4_FailedLookup;
    }
    delete (cap);
    return seL4_NoError;
}

/* ------------------------------------------------------------------------
 * Threads
 * --------------------------------------------------------------------- */

static seL4_Error set_stopped(seL4_CPtr tcb, bool stop)
{
    const struct cap *cap = own(tcb, THREAD);

    if ((fails() && !(stop && can_stop)) || cap == NULL || cap->object >= DOMAINS) {
        return seL4_InvalidCapability;
    }
    stopped[cap->object] = stop;
    return seL4_NoError;
}

seL4_Error seL4_TCB_Suspend(seL4_CPtr tcb)
{
    return set_stopped(tcb, true);
}

seL4_Error seL4_TCB_Resume(seL4_CPtr tcb)
{
    return set_stopped(tcb, false);
}

seL4_Error seL4_TCB_SetPriority(seL4_CPtr tcb, seL4_CPtr authority, seL4_Word to)
{
    if (fails() || tcb != seL4_CapInitThreadTCB || authority != seL4_CapInitThreadTCB
        || to > seL4_MaxPrio) {
        return seL4_InvalidArgument;
    }
    priority = to;
    return seL4_NoError;
}

seL4_Error seL4_TCB_ReadRegisters(seL4_CPtr tcb, int suspend, seL4_Uint8 flags, seL4_Word count,
                                  seL4_UserContext *regs)
{
    const struct cap *cap = own(tcb, THREAD);

    if (fails() || cap == NULL || cap->object >= DOMAINS || suspend != 0 || flags != 0
        || count != 1) {
        return seL4_InvalidArgument;
    }
    regs->rip = counters[cap->object];
    return seL4_NoError;
}

/* ------------------------------------------------------------------------
 * Pages
 * --------------------------------------------------------------------- */

static seL4_Error map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr, seL4_CapRights_t rights,
                      seL4_Word attributes)
{
    struct cap *cap = own(frame, FRAME);
    seL4_Word access = rights.words[0] & (RIGHT_READ | RIGHT_WRITE);

    if (fails() || cap == NULL || own(vspace, VSPACE) == NULL) {
        return seL4_InvalidCapability;
    }
    if (cap->vspace != 0 && (cap->vspace != vspace || cap->vaddr != vaddr)) {
        return seL4_InvalidArgument;
    }
    cap->vspace = vspace;
    cap->vaddr = vaddr;
    /* The hardware has no write without read, and seL4 then gives neither. */
    cap->access = (access & RIGHT_READ) != 0 ? access & cap->rights : 0;
    cap->attributes = attributes;
    return seL4_NoError;
}

static seL4_Error unmap(seL4_CPtr frame)
{
    struct cap *cap = own(frame, FRAME);

    if (fails() || cap == NULL) {
        return seL4_InvalidCapability;
    }
    cap->vspace = 0;
    cap->access = 0;
    return seL4_NoError;
}

seL4_Error seL4_X86_Page_Map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr,
                             seL4_CapRights_t rights, seL4_Word attributes)
{
    return map(frame, vspace, vaddr, rights, attributes);
}

seL4_Error seL4_X86_Page_Unmap(seL4_CPtr frame)
{
    return unmap(frame);
}

seL4_Error seL4_ARM_Page_Map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr,
                             seL4_CapRights_t rights, seL4_Word attributes)
{
    return map(frame, vspace, vaddr, rights, attributes);
}

seL4_Error seL4_ARM_Page_Unmap(seL4_CPtr frame)
{
    return unmap(frame);
}

/* ------------------------------------------------------------------------
 * Tool servers
 * --------------------------------------------------------------------- */

void seL4_Signal(seL4_CPtr notification)
{
    const struct cap *cap = own(notification, NOTIFICATION);

    if (cap != NULL && cap->badge == AGENTIC_TOOL_MONITOR_BADGE) {
        servers[cap->object].signalled = true;
    }
}

static void run_server(uint32_t object)
{
    struct server *s = &servers[object];
    struct agentic_tool_mailbox *box = &boxes[object];

    if (!s->busy && s->signalled) {
        *s = (struct server){.busy = true,
                             .due = server_delay,
                             .number = box->number,
                             .steps = box->steps,
                             .badge = box->badge};
    }
    if (!s->busy) {
        return;
    }
    if (s->due > 0) {
        s->due--;
        return;
    }
    if (!server_refuses && (s->steps & AGENTIC_TOOL_DRAIN) != 0) {
        waiting[object][s->badge] = false;
    }
    if (!server_refuses && (s->steps & AGENTIC_TOOL_ABORT) != 0) {
        inflight[object][s->badge] = false;
    }
    box->ok = !server_refuses;
    box->answered = s->number;
    s->busy = false;
}

/* The scheduler gives a turn to every thread of the highest priority that is ready. */
void seL4_Yield(void)
{
    if (priority > AGENTIC_PRIORITY_TOOL) {
        return;
    }
    for (uint32_t object = PAGES; object < OBJECTS; object++) {
        run_server(object);
    }
    agents_ran += priority < AGENTIC_PRIORITY_TOOL;
}

/* ------------------------------------------------------------------------
 * The system, as sandbox/system/capdl/write_spec.py would describe it
 * --------------------------------------------------------------------- */

static struct agentic_start_domain domains[DOMAINS];
static struct agentic_start_object objects[OBJECTS];
static struct agentic_object_setup setups[OBJECTS] = {
    [SCRATCH] = {.kind = AGENTIC_KIND_BUFFER,
                 .clearance = AGENTIC_LABEL_ALL,
                 .server = SERVER_A,
                 .badge_first = 1,
                 .badge_last = 60},
    [PRIVATE] = {.kind = AGENTIC_KIND_BUFFER,
                 .label = 1,
                 .clearance = AGENTIC_LABEL_ALL,
                 .server = SERVER_B,
                 .badge_first = 61,
                 .badge_last = 120},
    [SHARED] = {.kind = AGENTIC_KIND_BUFFER,
                .label = 3,
                .clearance = AGENTIC_LABEL_ALL,
                .server = AGENTIC_NO_SERVER},
    [VAULT] = {.kind = AGENTIC_KIND_STORE,
               .label = 1,
               .clearance = AGENTIC_LABEL_ALL,
               .server = AGENTIC_NO_SERVER},
    [PEOPLE] = {.kind = AGENTIC_KIND_STORE,
                .label = 2,
                .clearance = AGENTIC_LABEL_ALL,
                .server = AGENTIC_NO_SERVER},
    [NET] = {.kind = AGENTIC_KIND_TOOL, .server = SERVER_A},
    [INTERNAL] = {.kind = AGENTIC_KIND_TOOL, .clearance = AGENTIC_LABEL_ALL, .server = SERVER_A},
    [INBOX] = {.kind = AGENTIC_KIND_TOOL,
               .label = 2,
               .clearance = AGENTIC_LABEL_ALL,
               .server = SERVER_B},
    [CLEAN] = {.kind = AGENTIC_KIND_SANITISER, .server = SERVER_B},
};
static struct agentic_start_window windows[WINDOWS];
#define NO_LABELS 2u
static uint64_t flags = 1; /* another flag, which start.c has to pass over */

const struct agentic_start agentic_start = {
    .domains = domains,
    .setups = setups,
    .objects = objects,
    .windows = windows,
    .domain_count = DOMAINS,
    .object_count = OBJECTS,
    .window_count = WINDOWS,
    .first_grant_slot = GRANT_SLOT(0),
    .grant_slot_count = GRANT_SLOTS,
    .flags = (seL4_Word)&flags,
    .no_labels = NO_LABELS,
    .slots = MONITOR_SLOTS,
    .held = HELD,
};

static void put(seL4_CPtr slot, enum type type, uint32_t object, seL4_Word rights)
{
    monitor_cspace[slot] =
        (struct cap){.type = type, .object = object, .rights = rights, .revocable = true};
}

static void describe_window(uint32_t window, uint32_t object, uint32_t domain, bool for_server)
{
    put(FRAME_SLOT(window), FRAME, object, RIGHT_READ | RIGHT_WRITE);
    windows[window] = (struct agentic_start_window){
        object,     domain, FRAME_SLOT(window), VSPACE_SLOT(domain), 0x60000000u + 0x1000u * object,
        for_server,
    };
}

/* What the loader has done before the monitor starts. */
void kernel_load(void)
{
    put(seL4_CapInitThreadTCB, THREAD, DOMAINS, 0);
    put(seL4_CapInitThreadCNode, CNODE, CLIENTS, 0);
    for (uint32_t d = 0; d < DOMAINS; d++) {
        put(THREAD_SLOT(d), THREAD, d, 0);
        put(VSPACE_SLOT(d), VSPACE, d, 0);
        domains[d] = (struct agentic_start_domain){THREAD_SLOT(d), seL4_CapNull, ENTRY(d)};
        counters[d] = ENTRY(d);
        if (d < CLIENTS) {
            put(CNODE_SLOT(d), CNODE, d, 0);
            domains[d].cnode = CNODE_SLOT(d);
        }
    }
    for (uint32_t o = PAGES; o < OBJECTS; o++) {
        put(ENDPOINT_SLOT(o), ENDPOINT, o, RIGHT_WRITE | RIGHT_GRANT_REPLY);
        put(SIGNAL_SLOT(o), NOTIFICATION, o, RIGHT_WRITE);
        monitor_cspace[SIGNAL_SLOT(o)].badge = AGENTIC_TOOL_MONITOR_BADGE;
        objects[o].endpoint = ENDPOINT_SLOT(o);
        objects[o].signal = SIGNAL_SLOT(o);
        objects[o].box = (seL4_Word)&boxes[o];
    }
    for (uint32_t o = 0; o < PAGES; o++) {
        objects[o].view = setups[o].kind == AGENTIC_KIND_BUFFER ? (seL4_Word)pages[o] : 0;
        for (uint32_t d = 0; d < CLIENTS; d++) {
            describe_window(2u + o * CLIENTS + d, o, d, false);
        }
    }
    describe_window(0, SCRATCH, SERVER_A, true);
    describe_window(1, PRIVATE, SERVER_B, true);
}

/* start.c calls this last, when the monitor is ready. */
void agentic_serve(struct agentic_monitor *m, seL4_CPtr control)
{
    (void)control;
    monitor = m;
}

void agentic_console_open(unsigned long vaddr)
{
    (void)vaddr;
}

/* ------------------------------------------------------------------------
 * Control and observation, called from Python
 * --------------------------------------------------------------------- */

uint32_t kernel_request(uint64_t op, const uint64_t *args, uint32_t count, uint64_t *value)
{
    struct agentic_reply r = agentic_dispatch(monitor, op, args, count);
    *value = r.value;
    return (uint32_t)r.status;
}

bool kernel_ready(void)
{
    return monitor != NULL;
}

/* The calls from the nth to the last one from now fail. 0, 0: none. */
void kernel_fail(uint32_t first, uint32_t last)
{
    fail_first = first == 0 ? 0 : calls + first;
    fail_last = calls + last;
}

/* The nth call from now fails as well. */
void kernel_fail_also(uint32_t nth)
{
    fail_also = calls + nth;
}

/* What the monitor asked an object's server to do last. */
uint32_t kernel_asked(uint32_t object)
{
    return (uint32_t)boxes[object].steps;
}

/* The refinement proofs assume this where several calls may fail (plat_can_stop). */
void kernel_can_stop(void)
{
    can_stop = true;
}

uint32_t kernel_calls(void)
{
    return calls;
}

void kernel_servers(uint32_t delay, bool refuse)
{
    server_delay = delay;
    server_refuses = refuse;
}

/* A client's message arrives, and its call begins if it can make one. */
void kernel_message(uint32_t object, uint32_t badge, bool call)
{
    waiting[object][badge] = true;
    inflight[object][badge] = call;
}

bool kernel_has_message(uint32_t object, uint32_t badge)
{
    return waiting[object][badge] || inflight[object][badge];
}

void kernel_write(uint32_t object)
{
    memset(pages[object], 0xff, sizeof pages[object]);
}

/* 0: the page is all zeros, 1: some of it is, 2: none of it is. */
uint32_t kernel_dirty(uint32_t object)
{
    seL4_Word zeros = 0;
    const seL4_Word words = sizeof pages[object] / sizeof pages[object][0];

    for (seL4_Word i = 0; i < words; i++) {
        zeros += pages[object][i] == 0;
    }
    return zeros == words ? 0 : zeros == 0 ? 2 : 1;
}

/* For a domain or, after the last one, the monitor: fills in a slot, type, object, badge
 * and rights for each of its capabilities. */
uint32_t kernel_caps(uint32_t domain, uint64_t (*rows)[5])
{
    const struct cap *cspace = domain < CLIENTS ? cspaces[domain] : monitor_cspace;
    const uint32_t slots = domain < CLIENTS ? CSPACE_SLOTS : MONITOR_SLOTS;
    uint32_t count = 0;

    for (uint32_t slot = 0; slot < slots; slot++) {
        const struct cap *c = &cspace[slot];
        if (c->type != EMPTY) {
            const uint64_t row[5] = {slot, c->type, c->object, c->badge, c->rights};
            memcpy(rows[count++], row, sizeof row);
        }
    }
    return count;
}

/* What a domain can do with an object's page: the monitor's rights for it, or 0. Adds
 * 256 if the mapping is not at its address, or has attributes other than `attributes`. */
uint32_t kernel_access(uint32_t object, uint32_t domain, uint64_t attributes)
{
    uint32_t access = 0;

    for (uint32_t w = 0; w < WINDOWS; w++) {
        const struct cap *c = &monitor_cspace[FRAME_SLOT(w)];
        if (c->object == object && c->vspace == VSPACE_SLOT(domain) && c->access != 0) {
            access |= (c->access & RIGHT_READ) != 0 ? AGENTIC_RIGHT_READ : 0;
            access |= (c->access & RIGHT_WRITE) != 0 ? AGENTIC_RIGHT_WRITE : 0;
            access |= c->vaddr != windows[w].vaddr || c->attributes != attributes ? 256u : 0;
        }
    }
    return access;
}

bool kernel_runs(uint32_t domain)
{
    return !stopped[domain];
}

bool kernel_agents_ran(void)
{
    return agents_ran != 0 || priority != AGENTIC_PRIORITY_MONITOR;
}

/* What the monitor's core has on record. Rights are 0 if the capability is gone. */
uint32_t core_slots(uint32_t domain)
{
    return monitor->pds[domain].slots;
}

void core_cap(uint32_t domain, uint32_t slot, uint64_t row[4])
{
    const struct agentic_cap *c = &monitor->pds[domain].caps[slot];

    row[0] = c->live;
    row[1] = c->object;
    row[2] = c->badge;
    row[3] = c->live ? c->rights : 0;
}

bool core_failed(uint32_t domain)
{
    return monitor->pds[domain].failed;
}

uint64_t core_taint(uint32_t domain)
{
    return monitor->pds[domain].taint;
}

/* What a loader that goes wrong could leave, for start.c to notice. */
void kernel_move_counter(uint32_t domain)
{
    counters[domain] += 4;
}

void kernel_spare_cap(uint32_t slot)
{
    put(slot, ENDPOINT, NET, RIGHT_WRITE);
}

void kernel_no_labels(void)
{
    flags |= NO_LABELS;
}

/* Descriptions that the core refuses. */
void kernel_unknown_server(uint32_t object)
{
    setups[object].server = DOMAINS;
}

void kernel_impossible_badges(uint32_t object)
{
    setups[object].badge_first = 2;
    setups[object].badge_last = 1;
}

void kernel_lose_cap(uint32_t slot)
{
    monitor_cspace[slot] = (struct cap){0};
}

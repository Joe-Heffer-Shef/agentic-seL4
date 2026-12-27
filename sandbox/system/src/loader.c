/*
 * Loader: creates protection domains, tool endpoints, buffers and stores for a root task.
 * The sandbox image (boot.c) and the agent image (boot_agent.c) share it. Each domain's CSpace holds only what agentic_load_give puts there, and the
 * monitor's only what keep() names.
 */

#include <stdio.h>

#include <allocman/bootstrap.h>
#include <allocman/vka.h>
#include <sel4/sel4.h>
#include <sel4platsupport/bootinfo.h>
#include <sel4utils/mapping.h>
#include <sel4utils/process.h>
#include <sel4utils/sel4_zf_logif.h>
#include <sel4utils/vspace.h>
#include <simple-default/simple-default.h>
#include <simple/simple.h>
#include <utils/zf_log.h>
#include <vka/object.h>
#include <vspace/vspace.h>

#include <agentic/arch.h>
#include <agentic/clock.h>
#include <agentic/console.h>
#include <agentic/loader.h>
#include <agentic/platform.h>
#include <agentic/random.h>
#include <agentic/serve.h>
#include <agentic/snapshot.h>
#include <agentic/system.h>
#include <agentic/tool.h>
#include <agentic/uart.h>

#define POOL_SIZE (BIT(seL4_PageBits) * 64)
#define ROOT_CSPACE_BITS 16
#define MONITOR_CSPACE_BITS 12
#define FREE_MEMORY_MIN BIT(26) /* the domains of any image need much less */
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 512)

#define TOOL_ARGUMENTS 11 /* as tools/common/main.c reads them */

static char pool[POOL_SIZE];
static sel4utils_alloc_data_t vspace_data;
static simple_t simple;
static vka_t vka;
static vspace_t vspace;
static sel4utils_process_t processes[AGENTIC_MAX_PDS];
static vka_object_t cnodes[AGENTIC_MAX_PDS];

/* What a tool server is told about at its start, besides its endpoint. */
static struct {
    seL4_Word buffers; /* at TOOL_BUFFERS_VADDR, without gaps */
    bool sink;         /* at SINK_VADDR */
    bool link;         /* at LINK_VADDR */
    bool allowed;      /* at ALLOWED_VADDR */
    seL4_CPtr seed;    /* the second page at PRIVATE_VADDR, or 0 */
    seL4_Word seconds; /* the limit on a request over the link, or 0 */
} tool_pages[AGENTIC_MAX_PDS];

/* What wakes a tool server, the network domain or the clock. */
static seL4_CPtr notifications[AGENTIC_MAX_PDS];

/* The CSpace that the monitor will have, and what each of its slots is to hold: a slot
 * of the root task's CSpace, or 0 for none. */
static vka_object_t monitor_cnode;
static seL4_CPtr kept[BIT(MONITOR_CSPACE_BITS)];
static seL4_CPtr next_kept = seL4_CapInitThreadCNode + 1;

/* The monitor's capabilities to each domain's thread, CSpace and address space. */
static seL4_CPtr kept_vspaces[AGENTIC_MAX_PDS];
static seL4_CPtr kept_tcbs[AGENTIC_MAX_PDS];

/* The capabilities that came with new endpoints. They have every right, so
 * agentic_load_finish deletes them. */
static seL4_CPtr new_endpoints[AGENTIC_MAX_OBJECTS + AGENTIC_MAX_PDS];
static unsigned new_endpoint_count;

/* Buffers that agentic_load_finish maps for their servers, as only the monitor can. */
static bool server_mappings[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_PDS];

static void open_console(void);

/* A kernel lists a limited number of regions, and on bcm2711 most of the verified one's are
 * devices. pad_bcm2711.ld is what leaves enough memory in the rest. Stop here if it does
 * not, because running out later can look like some other fault. */
static void check_memory(const seL4_BootInfo *info)
{
    seL4_Word bytes = 0;

    for (seL4_Word i = 0; i < info->untyped.end - info->untyped.start; i++) {
        if (!info->untypedList[i].isDevice) {
            bytes += BIT(info->untypedList[i].sizeBits);
        }
    }
    ZF_LOGF_IF(bytes < FREE_MEMORY_MIN, "the kernel lists only %lu KB of free memory",
               (unsigned long)(bytes / 1024));
}

/* The number of the smallest free block of memory with at least 2^bits bytes. */
static seL4_Word find_untyped(const seL4_BootInfo *info, seL4_Word bits)
{
    const seL4_Word count = info->untyped.end - info->untyped.start;
    seL4_Word best = count;

    for (seL4_Word i = 0; i < count; i++) {
        const seL4_UntypedDesc *block = &info->untypedList[i];
        if (!block->isDevice && block->sizeBits >= bits
            && (best == count || block->sizeBits < info->untypedList[best].sizeBits)) {
            best = i;
        }
    }
    ZF_LOGF_IF(best == count, "no block of memory has %lu bits", (unsigned long)bits);
    return best;
}

static int move_capability(seL4_CPtr to, seL4_CPtr cnode, seL4_CPtr from)
{
    return seL4_CNode_Move(seL4_CapInitThreadCNode, to, seL4_WordBits, cnode, from, seL4_WordBits);
}

/* Move the root task to a larger CSpace, with every capability in the slot that it had. The
 * kernel's configuration sets the size of the first one, and the 2^12 slots of the verified
 * configuration are too few. The library's bootstrap_new_1level_simple cannot do this: it
 * puts the new CNode in slot 1, which is the thread's. */
static void enlarge_cspace(seL4_BootInfo *info)
{
    const seL4_Word guard = seL4_CNode_CapData_new(0, seL4_WordBits - ROOT_CSPACE_BITS).words[0];
    const seL4_CPtr cnode = info->empty.start;       /* a slot of the old CSpace */
    const seL4_CPtr old = BIT(ROOT_CSPACE_BITS) - 1; /* and two of the new: the old CNode's, */
    const seL4_CPtr used = old - 1;                  /* and that of the block behind the new */
    const seL4_Word block = find_untyped(info, ROOT_CSPACE_BITS + seL4_SlotBits);

    int error = seL4_Untyped_Retype(info->untyped.start + block, seL4_CapTableObject,
                                    ROOT_CSPACE_BITS, seL4_CapInitThreadCNode, 0, 0, cnode, 1);
    ZF_LOGF_IFERR(error, "cannot create a CNode");
    error = seL4_CNode_Mint(cnode, seL4_CapInitThreadCNode, ROOT_CSPACE_BITS,
                            seL4_CapInitThreadCNode, cnode, seL4_WordBits, seL4_AllRights, guard);
    ZF_LOGF_IFERR(error, "cannot give the CNode to itself");
    error = seL4_CNode_Copy(cnode, old, ROOT_CSPACE_BITS, seL4_CapInitThreadCNode,
                            seL4_CapInitThreadCNode, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot keep the old CNode");
    error = seL4_TCB_SetSpace(seL4_CapInitThreadTCB, seL4_CapNull, cnode, guard,
                              seL4_CapInitThreadVSpace, 0);
    ZF_LOGF_IFERR(error, "cannot change the CSpace");

    for (seL4_CPtr slot = 1; slot < info->empty.start; slot++) {
        if (slot == seL4_CapInitThreadCNode) {
            continue;
        }
        error = move_capability(slot, old, slot);
        /* Slots for what the machine or the configuration lacks are empty. */
        ZF_LOGF_IF(error != seL4_NoError && error != seL4_FailedLookup, "cannot move slot %lu",
                   (unsigned long)slot);
    }

    /* Take the block off the kernel's list, or the allocator would use it. The last block
     * takes its place, because a block's slot follows from its place in the list. */
    const seL4_CPtr place = info->untyped.start + block;
    const seL4_CPtr last = --info->untyped.end;
    error = move_capability(used, seL4_CapInitThreadCNode, place);
    ZF_LOGF_IFERR(error, "cannot move the block");
    if (place != last) {
        error = move_capability(place, seL4_CapInitThreadCNode, last);
        ZF_LOGF_IFERR(error, "cannot move the last block");
        info->untypedList[block] = info->untypedList[last - info->untyped.start];
    }
    info->empty.end = used;
    info->initThreadCNodeSizeBits = ROOT_CSPACE_BITS;
}

void agentic_load_init(void)
{
    seL4_BootInfo *info = platsupport_get_bootinfo();
    ZF_LOGF_IF(info == NULL, "no boot info");
    check_memory(info);
    enlarge_cspace(info);
    simple_default_init_bootinfo(&simple, info);

    allocman_t *allocman = bootstrap_use_current_simple(&simple, POOL_SIZE, pool);
    ZF_LOGF_IF(allocman == NULL, "cannot create the allocator");
    allocman_make_vka(&vka, allocman);

    int error = sel4utils_bootstrap_vspace_with_bootinfo_leaky(&vspace, &vspace_data,
                                                               simple_get_pd(&simple), &vka, info);
    ZF_LOGF_IFERR(error, "cannot set up the address space");

    void *vaddr;
    reservation_t r = vspace_reserve_range(&vspace, VIRTUAL_POOL_SIZE, seL4_AllRights, 1, &vaddr);
    ZF_LOGF_IF(r.res == NULL, "cannot reserve memory for the allocator");
    bootstrap_configure_virtual_pool(allocman, vaddr, VIRTUAL_POOL_SIZE, simple_get_pd(&simple));
    error = vka_alloc_cnode_object(&vka, MONITOR_CSPACE_BITS, &monitor_cnode);
    ZF_LOGF_IFERR(error, "cannot create the monitor's CSpace");
    open_console();
}

/* The monitor needs this capability. Returns the slot that it will have there, which is
 * the number to give to the monitor's platform code. The capability moves only in
 * agentic_load_finish, so the root task goes on using its own number for it. */
static seL4_CPtr keep(seL4_CPtr cap)
{
    ZF_LOGF_IF(next_kept >= BIT(MONITOR_CSPACE_BITS), "the monitor has too many capabilities");
    kept[next_kept] = cap;
    return next_kept++;
}

void agentic_load_grant_slots(unsigned count)
{
    for (unsigned i = 0; i < count; i++) {
        agentic_plat_add_slot(keep(seL4_CapNull));
    }
}

static seL4_CPtr new_slot(void)
{
    seL4_CPtr slot;
    ZF_LOGF_IFERR(vka_cspace_alloc(&vka, &slot), "no slots left");
    return slot;
}

/* The only function that puts a capability in a domain's CSpace. */
void agentic_load_give(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr cap, seL4_CapRights_t rights,
                       seL4_Word badge)
{
    int error = seL4_CNode_Mint(cnodes[pd].cptr, slot, CSPACE_BITS, seL4_CapInitThreadCNode, cap,
                                seL4_WordBits, rights, badge);
    ZF_LOGF_IFERR(error, "cannot give domain %u a capability", pd);
}

/* `extra_bits` is the size of a second CNode that the domain's addresses reach. */
void agentic_load_domain(agentic_pd_id_t pd, const char *name, const char *image, uint8_t priority,
                         seL4_CPtr fault, int extra_bits)
{
    ZF_LOGF_IF(priority >= AGENTIC_PRIORITY_MONITOR, "%s could run before the monitor", name);
    int error = vka_alloc_cnode_object(&vka, CSPACE_BITS, &cnodes[pd]);
    ZF_LOGF_IFERR(error, "cannot create a CSpace for %s", name);

    /* sel4utils adds capabilities to a CSpace only if it creates it, so give it
     * ours. The size has to be set first, for the guard. */
    sel4utils_process_config_t config = process_config_default_simple(&simple, image, priority);
    config = process_config_create_cnode(config, CSPACE_BITS + extra_bits);
    config = process_config_cnode(config, cnodes[pd]);
    config = process_config_fault_cptr(config, fault);
    error = sel4utils_configure_process_custom(&processes[pd], &vka, &vspace, config);
    ZF_LOGF_IFERR(error, "cannot create %s", name);
    NAME_THREAD(processes[pd].thread.tcb.cptr, name);
    kept_tcbs[pd] = keep(processes[pd].thread.tcb.cptr);
    agentic_plat_set_tcb(pd, kept_tcbs[pd]);
    kept_vspaces[pd] = keep(processes[pd].pd.cptr);
    agentic_snapshot_domain(name, processes[pd].thread.tcb.cptr, cnodes[pd].cptr,
                            processes[pd].pd.cptr);
}

/* Let the monitor put endpoint capabilities in a domain's CSpace. */
void agentic_load_accept_grants(agentic_pd_id_t pd)
{
    agentic_plat_set_cspace(pd, keep(cnodes[pd].cptr), CSPACE_BITS, SLOT_GRANT(0));
}

static seL4_CPtr new_frame(void)
{
    vka_object_t frame;
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a frame");
    return frame.cptr;
}

static seL4_CPtr memory_at(seL4_Word paddr)
{
    vka_object_t frame;
    int error = vka_alloc_frame_at(&vka, seL4_PageBits, paddr, &frame);
    ZF_LOGF_IFERR(error, "cannot get the page at 0x%lx", (unsigned long)paddr);
    return frame.cptr;
}

static seL4_CPtr copy_frame(seL4_CPtr original)
{
    seL4_CPtr copy = new_slot();
    int error = seL4_CNode_Copy(seL4_CapInitThreadCNode, copy, seL4_WordBits,
                                seL4_CapInitThreadCNode, original, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a frame capability");
    return copy;
}

static void *map_for_monitor(seL4_CPtr frame)
{
    void *view = vspace_map_pages(&vspace, &frame, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a frame for the monitor");
    return view;
}

static void map_page(agentic_pd_id_t pd, seL4_CPtr original, seL4_Word vaddr,
                     seL4_CapRights_t rights, bool cacheable)
{
    seL4_CPtr copy = copy_frame(original);
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)vaddr,
                                              BIT(seL4_PageBits), rights, cacheable);
    ZF_LOGF_IF(r.res == NULL, "address 0x%lx of domain %u is in use", vaddr, pd);
    int error = vspace_map_pages_at_vaddr(&processes[pd].vspace, &copy, NULL, (void *)vaddr, 1,
                                          seL4_PageBits, r);
    ZF_LOGF_IFERR(error, "cannot map a page for domain %u", pd);
}

/* Give a domain a page for good. The monitor cannot take it away. */
static void map_for_good(agentic_pd_id_t pd, seL4_CPtr original, seL4_Word vaddr,
                         seL4_CapRights_t rights)
{
    map_page(pd, original, vaddr, rights, true);
}

/* A page that the monitor and a tool server both see. Returns the monitor's view. */
static void *share_mailbox(agentic_pd_id_t server)
{
    seL4_CPtr frame = new_frame();
    map_for_good(server, frame, MAILBOX_VADDR, seL4_AllRights);
    return map_for_monitor(frame);
}

seL4_CPtr agentic_load_endpoint(void)
{
    vka_object_t endpoint;
    int error = vka_alloc_endpoint(&vka, &endpoint);
    ZF_LOGF_IFERR(error, "cannot create an endpoint");
    ZF_LOGF_IF(new_endpoint_count >= ARRAY_SIZE(new_endpoints), "too many endpoints");
    new_endpoints[new_endpoint_count++] = endpoint.cptr;
    return endpoint.cptr;
}

/* A tool's endpoint, and how the monitor reaches its server: a mailbox, and a
 * notification bound to the server's thread, to which the server has no capability. */
seL4_CPtr agentic_load_tool(agentic_object_id_t object, agentic_pd_id_t server)
{
    vka_object_t notification;
    const seL4_CPtr endpoint = agentic_load_endpoint();
    const seL4_CPtr sends = new_slot(), signal = new_slot();
    /* The rights that the monitor passes on (platform_sel4.c), and no more. */
    int error =
        seL4_CNode_Copy(seL4_CapInitThreadCNode, sends, seL4_WordBits, seL4_CapInitThreadCNode,
                        endpoint, seL4_WordBits, seL4_CapRights_new(1, 0, 0, 1));
    ZF_LOGF_IFERR(error, "cannot copy a tool's endpoint");
    error = vka_alloc_notification(&vka, &notification);
    ZF_LOGF_IFERR(error, "cannot create a notification");
    error = seL4_CNode_Mint(seL4_CapInitThreadCNode, signal, seL4_WordBits, seL4_CapInitThreadCNode,
                            notification.cptr, seL4_WordBits, seL4_CanWrite,
                            AGENTIC_TOOL_MONITOR_BADGE);
    ZF_LOGF_IFERR(error, "cannot badge a notification");
    error = seL4_TCB_BindNotification(processes[server].thread.tcb.cptr, notification.cptr);
    ZF_LOGF_IFERR(error, "cannot bind a notification");
    notifications[server] = notification.cptr;
    agentic_plat_set_endpoint(object, keep(sends), keep(signal), share_mailbox(server));
    return endpoint;
}

/* A tool server receives on its endpoint and saves the callers it answers later
 * in a separate CNode (tools/common/main.c). */
seL4_CPtr agentic_load_tool_server(agentic_pd_id_t pd, agentic_object_id_t object, const char *name,
                                   const char *image, seL4_CPtr reports)
{
    vka_object_t replies;
    int error = vka_alloc_cnode_object(&vka, AGENTIC_TOOL_CLIENT_BITS, &replies);
    ZF_LOGF_IFERR(error, "cannot create a reply CNode");

    agentic_load_domain(pd, name, image, AGENTIC_PRIORITY_TOOL, reports, AGENTIC_TOOL_CLIENT_BITS);
    agentic_load_give(pd, TOOL_SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1),
                      BADGE_FAULT(pd));
    seL4_CPtr endpoint = agentic_load_tool(object, pd);
    agentic_load_give(pd, TOOL_SLOT_ENDPOINT, endpoint, seL4_CanRead, 0);
    agentic_load_give(pd, TOOL_SLOT_REPLIES, replies.cptr, seL4_AllRights, 0);
    error = seL4_CNode_Copy(replies.cptr, 0, AGENTIC_TOOL_CLIENT_BITS, seL4_CapInitThreadCNode,
                            replies.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot give %s its reply CNode", name);
    return endpoint;
}

/* Let a domain have the buffer or store, without giving it access yet. */
static void add_frame(agentic_object_id_t object, seL4_CPtr original, agentic_pd_id_t pd,
                      seL4_Word vaddr)
{
    seL4_CPtr vspace_root = processes[pd].pd.cptr;
    seL4_CPtr frame = copy_frame(original);

    /* Page_Map replaces whatever is mapped at the address without an error, so
     * keep the library away from it. */
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)vaddr,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the frame's address is in use");

    /* Mapping it once creates the page tables, which stay. */
    int error = sel4utils_map_page_leaky(&vka, vspace_root, frame, (void *)vaddr, seL4_CanRead, 1);
    ZF_LOGF_IFERR(error, "cannot create page tables for a frame");
    error = agentic_arch_unmap(frame);
    ZF_LOGF_IFERR(error, "cannot unmap a frame");
    agentic_plat_set_frame(object, pd, keep(frame), kept_vspaces[pd], vaddr);
}

static seL4_CPtr shared_frame(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr)
{
    seL4_CPtr frame = new_frame();
    for (agentic_pd_id_t pd = 0; pd < AGENTIC_MAX_PDS; pd++) {
        if ((domains & BIT(pd)) != 0) {
            add_frame(object, frame, pd, vaddr);
        }
    }
    return frame;
}

void agentic_load_buffer(agentic_object_id_t object, agentic_pd_id_t server, uint32_t domains,
                         seL4_Word vaddr)
{
    seL4_CPtr frame = shared_frame(object, domains, vaddr);
    agentic_plat_set_buffer(object, map_for_monitor(frame));
    server_mappings[object][server] = true;
}

void agentic_load_tool_buffer(struct agentic_monitor *m, agentic_object_id_t object,
                              agentic_pd_id_t server, uint32_t domains, seL4_Word vaddr)
{
    seL4_CPtr frame = shared_frame(object, domains, vaddr);
    seL4_Word index = tool_pages[server].buffers++;
    ZF_LOGF_IF(index >= AGENTIC_TOOL_BUFFERS, "too many buffers for domain %u", server);
    /* Badge 0 is not valid, so the first buffer has one badge fewer. */
    uint32_t first = AGENTIC_TOOL_BUF_BADGE((uint32_t)index, index == 0 ? 1u : 0u);
    uint32_t last = AGENTIC_TOOL_BUF_BADGE((uint32_t)index, AGENTIC_TOOL_BUF_BADGES);
    ZF_LOGF_IF(!agentic_set_badges(m, object, first, last), "wrong badges for a buffer");
    map_for_good(server, frame, TOOL_BUFFERS_VADDR + index * AGENTIC_TOOL_BUF_SIZE, seL4_AllRights);
    agentic_plat_set_buffer(object, map_for_monitor(frame));
}

void *agentic_load_store(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr,
                         seL4_Word first_word)
{
    void *view = map_for_monitor(shared_frame(object, domains, vaddr));
    *(volatile seL4_Word *)view = first_word;
    agentic_plat_set_store(object);
    return view;
}

void agentic_load_sink(agentic_pd_id_t server, agentic_pd_id_t reader)
{
    seL4_CPtr frame = new_frame();
    map_for_good(server, frame, SINK_VADDR, seL4_AllRights);
    map_for_good(reader, frame, SINK_VADDR, seL4_CanRead);
    tool_pages[server].sink = true;
}

/* A kernel that prints keeps the port for itself (console.h). */
static seL4_CPtr console;

static void open_console(void)
{
    if (config_set(CONFIG_PRINTING)) {
        return;
    }
    console = memory_at(CONSOLE_PADDR);
    seL4_CPtr copy = copy_frame(console);
    void *view = vspace_map_pages(&vspace, &copy, NULL, seL4_AllRights, 1, seL4_PageBits, 0);
    ZF_LOGF_IF(view == NULL, "cannot map the console");
    agentic_console_open((seL4_Word)view);
}

void agentic_load_console(agentic_pd_id_t pd)
{
    if (!config_set(CONFIG_PRINTING)) {
        map_page(pd, console, CONSOLE_VADDR, seL4_AllRights, false);
    }
}

/* A device is a capability to I/O ports on pc99, and a page of device memory on Arm. */
#ifndef CONFIG_ARCH_ARM
static seL4_CPtr io_ports(seL4_Word first, seL4_Word last)
{
    seL4_CPtr ports = new_slot();
    int error = seL4_X86_IOPortControl_Issue(seL4_CapIOPortControl, first, last,
                                             seL4_CapInitThreadCNode, ports, seL4_WordBits);
    ZF_LOGF_IFERR(error, "cannot get the I/O ports from 0x%lx", (unsigned long)first);
    return ports;
}
#endif

static seL4_CPtr uart(void)
{
#ifdef CONFIG_ARCH_ARM
    return memory_at(UART_PADDR);
#else
    return io_ports(UART_FIRST_PORT, UART_FIRST_PORT + 7);
#endif
}

/* `slot` is used only where the port is a capability. */
static void give_uart(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr port)
{
#ifdef CONFIG_ARCH_ARM
    (void)slot;
    map_page(pd, port, UART_VADDR, seL4_AllRights, false);
#else
    agentic_load_give(pd, slot, port, seL4_AllRights, 0);
#endif
}

/* `line` is the number that the platform's interrupt controller has for the device. */
static seL4_CPtr interrupt(seL4_Word line)
{
    seL4_CPtr irq = new_slot();
#ifdef CONFIG_ARCH_ARM
    int error = seL4_IRQControl_GetTrigger(seL4_CapIRQControl, line, 0 /* level */,
                                           seL4_CapInitThreadCNode, irq, seL4_WordBits);
#else
    /* An ISA interrupt: edge triggered and active high. Any free vector will do. */
    static seL4_Word vector;
    int error = seL4_IRQControl_GetIOAPIC(seL4_CapIRQControl, seL4_CapInitThreadCNode, irq,
                                          seL4_WordBits, 0, line, 0, 0, vector++);
#endif
    ZF_LOGF_IFERR(error, "cannot get interrupt %lu", (unsigned long)line);
    return irq;
}

static seL4_CPtr new_events(agentic_pd_id_t pd)
{
    vka_object_t events;
    int error = vka_alloc_notification(&vka, &events);
    ZF_LOGF_IFERR(error, "cannot create a notification");
    notifications[pd] = events.cptr;
    return events.cptr;
}

/* A domain that waits for a device's interrupt and does not serve clients. */
static void load_driver(agentic_pd_id_t pd, const char *name, const char *image, seL4_Word line,
                        seL4_CPtr reports)
{
    seL4_CPtr events = new_events(pd);
    seL4_CPtr irq = interrupt(line), signal = new_slot();
    int error =
        seL4_CNode_Mint(seL4_CapInitThreadCNode, signal, seL4_WordBits, seL4_CapInitThreadCNode,
                        events, seL4_WordBits, seL4_CanWrite, NETWORK_EVENT_IRQ);
    ZF_LOGF_IFERR(error, "cannot badge a notification");
    error = seL4_IRQHandler_SetNotification(irq, signal);
    ZF_LOGF_IFERR(error, "cannot direct the interrupt");

    agentic_load_domain(pd, name, image, AGENTIC_PRIORITY_TOOL, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    agentic_load_give(pd, NETWORK_SLOT_IRQ, irq, seL4_AllRights, 0);
    agentic_load_give(pd, NETWORK_SLOT_EVENTS, events, seL4_CanRead, 0);
}

void agentic_load_network(agentic_pd_id_t pd, const char *name, const char *image,
                          seL4_CPtr reports)
{
#ifdef CONFIG_ARCH_ARM
    load_driver(pd, name, image, UART_IRQ, reports);
#else
    load_driver(pd, name, image, UART_IRQ_PIN, reports);
#endif
    give_uart(pd, NETWORK_SLOT_UART, uart());
}

void agentic_load_clock(agentic_pd_id_t pd, const char *name, const char *image, seL4_CPtr reports)
{
#ifdef CONFIG_ARCH_ARM
    agentic_load_domain(pd, name, image, PRIORITY_POLL, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    map_page(pd, memory_at(CLOCK_PADDR), CLOCK_VADDR, seL4_AllRights, false);
#else
    load_driver(pd, name, image, CLOCK_IRQ_PIN, reports);
    agentic_load_give(pd, CLOCK_SLOT_PORTS, io_ports(CLOCK_FIRST_PORT, CLOCK_FIRST_PORT + 1),
                      seL4_AllRights, 0);
#endif
}

void agentic_load_limit(agentic_pd_id_t server, agentic_pd_id_t clock,
                        enum agentic_link_service service, seL4_Word seconds)
{
    agentic_load_give(clock, CLOCK_SLOT_TICK(service), notifications[server], seL4_CanWrite,
                      AGENTIC_TOOL_CLOCK_BADGE);
    tool_pages[server].seconds = seconds;
}

void agentic_load_ticks(agentic_pd_id_t network, agentic_pd_id_t clock)
{
    agentic_load_give(clock, CLOCK_SLOT_TICK_NETWORK, notifications[network], seL4_CanWrite,
                      NETWORK_EVENT_CLOCK);
}

/* Each side can write one page and signal the other. Neither can block the other, and
 * the page a request comes from tells the network domain which service it is for. */
void agentic_load_link(agentic_pd_id_t server, agentic_pd_id_t network,
                       enum agentic_link_service service)
{
    seL4_CPtr request = new_frame(), answer = new_frame();
    seL4_Word far = NETWORK_LINK_VADDR(service);

    map_for_good(server, request, LINK_VADDR, seL4_AllRights);
    map_for_good(network, request, far, seL4_CanRead);
    map_for_good(server, answer, LINK_VADDR + BIT(seL4_PageBits), seL4_CanRead);
    map_for_good(network, answer, far + BIT(seL4_PageBits), seL4_AllRights);
    agentic_load_give(server, TOOL_SLOT_NETWORK, notifications[network], seL4_CanWrite,
                      NETWORK_EVENT_LINK(service));
    agentic_load_give(network, NETWORK_SLOT_WAKE(service), notifications[server], seL4_CanWrite,
                      AGENTIC_TOOL_LINK_BADGE);
    tool_pages[server].link = true;
}

char *agentic_load_allowed(agentic_pd_id_t server)
{
    seL4_CPtr frame = new_frame();

    map_for_good(server, frame, ALLOWED_VADDR, seL4_CanRead);
    tool_pages[server].allowed = true;
    return map_for_monitor(frame);
}

void *agentic_load_private(agentic_pd_id_t server)
{
    seL4_CPtr settings = new_frame(), seed = new_frame();

    map_for_good(server, settings, PRIVATE_VADDR, seL4_CanRead);
    map_for_good(server, seed, PRIVATE_VADDR + BIT(seL4_PageBits), seL4_CanRead);
    tool_pages[server].seed = seed;
    return map_for_monitor(settings);
}

void agentic_load_forget(void *view)
{
    vspace_unmap_pages(&vspace, view, 1, seL4_PageBits, VSPACE_PRESERVE);
}

/* It runs before the servers, which have a lower priority. */
void agentic_load_random(agentic_pd_id_t pd, const char *name, const char *image, seL4_CPtr reports)
{
    seL4_CPtr events = new_events(pd);

    agentic_load_domain(pd, name, image, PRIORITY_SUPERVISOR, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    agentic_load_give(pd, RANDOM_SLOT_EVENTS, events, seL4_CanRead, 0);
#ifdef CONFIG_ARCH_ARM
    map_page(pd, memory_at(RANDOM_PADDR), RANDOM_VADDR, seL4_AllRights, false);
#endif
}

void agentic_load_seed(agentic_pd_id_t random, agentic_pd_id_t server,
                       enum agentic_link_service service)
{
    map_for_good(random, tool_pages[server].seed, SEED_VADDR(service), seL4_AllRights);
}

void agentic_load_give_cspace(agentic_pd_id_t pd, seL4_Word slot, agentic_pd_id_t of)
{
    agentic_load_give(pd, slot, cnodes[of].cptr, seL4_AllRights, 0);
}

void agentic_load_start(agentic_pd_id_t pd, bool tool)
{
    char arguments[TOOL_ARGUMENTS][WORD_STRING_SIZE];
    char *argv[TOOL_ARGUMENTS];

    sel4utils_create_word_args(arguments, argv, TOOL_ARGUMENTS, TOOL_ADDRESS(TOOL_SLOT_ENDPOINT),
                               TOOL_ADDRESS(TOOL_SLOT_REPLIES), MAILBOX_VADDR, TOOL_BUFFERS_VADDR,
                               tool_pages[pd].buffers, tool_pages[pd].sink ? SINK_VADDR : 0ul,
                               tool_pages[pd].link ? LINK_VADDR : 0ul,
                               tool_pages[pd].link ? TOOL_ADDRESS(TOOL_SLOT_NETWORK) : 0ul,
                               tool_pages[pd].seconds, tool_pages[pd].allowed ? ALLOWED_VADDR : 0ul,
                               tool_pages[pd].seed != seL4_CapNull ? PRIVATE_VADDR : 0ul);
    int error = sel4utils_spawn_process_v(&processes[pd], &vka, &vspace, tool ? TOOL_ARGUMENTS : 0,
                                          tool ? argv : NULL, 1);
    ZF_LOGF_IFERR(error, "cannot start domain %u", pd);
}

/* How many slots of the monitor's CSpace are full. Copying from slot 0, which is empty,
 * never does anything, and the kernel looks at the destination first. */
static seL4_Word count_monitor_slots(void)
{
    seL4_Word full = 0;

    for (seL4_CPtr slot = 1; slot < BIT(MONITOR_CSPACE_BITS); slot++) {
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
    for (agentic_object_id_t object = 0; object < AGENTIC_MAX_OBJECTS; object++) {
        for (agentic_pd_id_t pd = 0; pd < AGENTIC_MAX_PDS; pd++) {
            bool ok = !server_mappings[object][pd]
                      || agentic_plat_map(pd, object, AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
            ZF_LOGF_IF(!ok, "cannot map a buffer for its server");
        }
    }
}

/* The proofs about core.c start from a platform on which every domain can run and no
 * message has been sent (ready_plat in Agentic_C_Setup.thy). A domain that is still at its
 * entry point was started and has not run, so it has sent nothing. The caller has the
 * top priority, which keeps this true until it waits for the first request. */
static void check_nothing_ran(void)
{
    for (agentic_pd_id_t pd = 0; pd < AGENTIC_MAX_PDS; pd++) {
        seL4_UserContext regs = {0};

        if (kept_tcbs[pd] == seL4_CapNull) {
            continue;
        }
        /* The program counter comes first, on x86-64 and on AArch64. */
        int error = seL4_TCB_ReadRegisters(kept_tcbs[pd], false, 0, 1, &regs);
        ZF_LOGF_IFERR(error, "cannot read the registers of domain %u", pd);
        ZF_LOGF_IF(sel4utils_get_instruction_pointer(regs) != (seL4_Word)processes[pd].entry_point,
                   "domain %u is not ready to start", pd);
    }
}

/* seL4's integrity theorem counts every capability, even one that no thread can reach. It
 * allows none to the scheduler's domains, and none with the grant right on an endpoint
 * that an untrusted domain uses. */
static void delete_leftovers(void)
{
    int error = seL4_CNode_Delete(seL4_CapInitThreadCNode, seL4_CapDomain, seL4_WordBits);

    ZF_LOGF_IFERR(error, "cannot give up the control of domains");
    for (unsigned i = 0; i < new_endpoint_count; i++) {
        error = seL4_CNode_Delete(seL4_CapInitThreadCNode, new_endpoints[i], seL4_WordBits);
        ZF_LOGF_IFERR(error, "cannot give up an endpoint");
    }
}

/* The other capabilities stay, because deleting one to a page or a page table unmaps it.
 * The only capabilities to the root task's CNode are among its own contents, so once the
 * thread has left it no thread can reach it again. */
seL4_CPtr agentic_load_finish(seL4_CPtr control)
{
    const seL4_CPtr cnode = monitor_cnode.cptr;
    const seL4_Word guard = seL4_CNode_CapData_new(0, seL4_WordBits - MONITOR_CSPACE_BITS).words[0];
    const seL4_CPtr receive = keep(seL4_CapNull);
    seL4_Word expected = 3; /* the thread, the CNode and the control endpoint */

    agentic_snapshot_domains();
    /* The monitor only receives there. */
    int error = seL4_CNode_Mint(cnode, receive, MONITOR_CSPACE_BITS, seL4_CapInitThreadCNode,
                                control, seL4_WordBits, seL4_CanRead, 0);
    ZF_LOGF_IFERR(error, "cannot give the monitor its endpoint");
    for (seL4_CPtr slot = 1; slot < next_kept; slot++) {
        if (kept[slot] != seL4_CapNull) {
            error = seL4_CNode_Move(cnode, slot, MONITOR_CSPACE_BITS, seL4_CapInitThreadCNode,
                                    kept[slot], seL4_WordBits);
            ZF_LOGF_IFERR(error, "cannot move a capability to the monitor");
            expected++;
        }
    }
    delete_leftovers();
    agentic_snapshot_leftovers(BIT(ROOT_CSPACE_BITS));
    error =
        seL4_CNode_Copy(cnode, seL4_CapInitThreadTCB, MONITOR_CSPACE_BITS, seL4_CapInitThreadCNode,
                        seL4_CapInitThreadTCB, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot give the monitor its thread");
    error = seL4_CNode_Mint(cnode, seL4_CapInitThreadCNode, MONITOR_CSPACE_BITS,
                            seL4_CapInitThreadCNode, cnode, seL4_WordBits, seL4_AllRights, guard);
    ZF_LOGF_IFERR(error, "cannot give the monitor its CNode");
    error = seL4_TCB_SetSpace(seL4_CapInitThreadTCB, seL4_CapNull, cnode, guard,
                              seL4_CapInitThreadVSpace, 0);
    ZF_LOGF_IFERR(error, "cannot change the CSpace");

    seL4_Word held = count_monitor_slots();
    ZF_LOGF_IF(held != expected, "the monitor holds %lu capabilities, not %lu", (unsigned long)held,
               (unsigned long)expected);
    agentic_snapshot_self(BIT(MONITOR_CSPACE_BITS));
    map_for_servers();
    check_nothing_ran();
    printf("monitor: capabilities held: 0x%lx\n", (unsigned long)held);
    return receive;
}

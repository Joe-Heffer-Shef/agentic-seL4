/*
 * Start-up code of the root task: allocates kernel objects, builds protection
 * domains and loads their programs. x86-64 only.
 *
 * It uses libsel4 directly, without the seL4_libs allocators and loaders,
 * because it runs with every capability in the system and so counts towards
 * the trusted computing base (metric P3). Nothing is ever freed.
 */

#include <agentic/system.h>
#include <elf.h>

/* Where the root task maps buffers and pages being loaded. */
#define WINDOW_ADDR 0x10000000ul
#define WINDOW_PAGES 512ul
#define SCRATCH_ADDR (WINDOW_ADDR + (WINDOW_PAGES - 1) * AGENTIC_PAGE_SIZE)

static seL4_CPtr untyped;
static seL4_SlotPos slot_next, slot_end;
static seL4_Word windows_used;

void boot_print(const char *text)
{
    while (*text) {
        seL4_DebugPutChar(*text++);
    }
}

void boot_require(bool ok, const char *what)
{
    if (!ok) {
        boot_print("not ok - boot: ");
        boot_print(what);
        boot_print("\n");
        seL4_TCB_Suspend(seL4_CapInitThreadTCB);
        for (;;) {
        }
    }
}

seL4_CPtr boot_alloc_slot(void)
{
    boot_require(slot_next < slot_end, "out of CSpace slots");
    return slot_next++;
}

seL4_CPtr boot_alloc_object(seL4_Word type, seL4_Word size_bits)
{
    seL4_CPtr slot = boot_alloc_slot();
    boot_require(seL4_Untyped_Retype(untyped, type, size_bits, seL4_CapInitThreadCNode, 0, 0,
                                     slot, 1) == seL4_NoError, "retype");
    return slot;
}

static void map_page(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word address, bool writable)
{
    boot_require(seL4_X86_Page_Map(frame, vspace, address,
                                   writable ? seL4_ReadWrite : seL4_CanRead,
                                   seL4_X86_Default_VMAttributes) == seL4_NoError, "map page");
}

static void map_page_table(seL4_CPtr vspace, seL4_Word address)
{
    seL4_CPtr table = boot_alloc_object(seL4_X86_PageTableObject, seL4_PageTableBits);
    boot_require(seL4_X86_PageTable_Map(table, vspace, address, seL4_X86_Default_VMAttributes)
                 == seL4_NoError, "map page table");
}

void boot_init(const seL4_BootInfo *info)
{
    /* Everything comes from the largest block of ordinary memory. */
    seL4_Word best = 0;
    for (seL4_Word i = 0; i < info->untyped.end - info->untyped.start; i++) {
        const seL4_UntypedDesc *desc = &info->untypedList[i];
        if (!desc->isDevice && desc->sizeBits > best) {
            best = desc->sizeBits;
            untyped = info->untyped.start + i;
        }
    }
    slot_next = info->empty.start;
    slot_end = info->empty.end;
    boot_require(best != 0, "no memory");
    map_page_table(seL4_CapInitThreadVSpace, WINDOW_ADDR);
}

seL4_CPtr boot_alloc_buffer(volatile seL4_Word **window)
{
    boot_require(windows_used < WINDOW_PAGES - 1, "out of buffer windows");
    seL4_Word address = WINDOW_ADDR + windows_used++ * AGENTIC_PAGE_SIZE;
    seL4_CPtr frame = boot_alloc_object(seL4_X86_4K, seL4_PageBits); /* zeroed by the kernel */
    map_page(frame, seL4_CapInitThreadVSpace, address, true);
    *window = (volatile seL4_Word *)address;
    return frame;
}

/* Copy the part of a segment that falls in one page into a new frame. */
static void load_page(const struct boot_pd *pd, const char *elf, const Elf64_Phdr *ph,
                      seL4_Word page)
{
    seL4_CPtr frame = boot_alloc_object(seL4_X86_4K, seL4_PageBits);
    map_page(frame, seL4_CapInitThreadVSpace, SCRATCH_ADDR, true);
    volatile char *out = (volatile char *)SCRATCH_ADDR;
    for (seL4_Word i = 0; i < AGENTIC_PAGE_SIZE; i++) {
        seL4_Word address = page + i;
        if (address >= ph->p_vaddr && address < ph->p_vaddr + ph->p_filesz) {
            out[i] = elf[ph->p_offset + (address - ph->p_vaddr)];
        }
    }
    boot_require(seL4_X86_Page_Unmap(frame) == seL4_NoError, "unmap scratch page");
    map_page(frame, pd->vspace, page, ph->p_flags & PF_W);
}

static void load_elf(const struct boot_pd *pd, const char *elf)
{
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)elf;
    boot_require(eh->e_ident[EI_MAG0] == ELFMAG0 && eh->e_ident[EI_MAG1] == ELFMAG1
                 && eh->e_ident[EI_MAG2] == ELFMAG2 && eh->e_ident[EI_MAG3] == ELFMAG3
                 && eh->e_machine == EM_X86_64, "program is not an x86-64 ELF file");
    const Elf64_Phdr *ph = (const Elf64_Phdr *)(elf + eh->e_phoff);
    for (int i = 0; i < eh->e_phnum; i++) {
        if (ph[i].p_type != PT_LOAD) {
            continue;
        }
        seL4_Word page = ph[i].p_vaddr & ~(AGENTIC_PAGE_SIZE - 1);
        for (; page < ph[i].p_vaddr + ph[i].p_memsz; page += AGENTIC_PAGE_SIZE) {
            load_page(pd, elf, &ph[i], page);
        }
    }
    seL4_UserContext regs = {
        .rip = eh->e_entry,
        /* The ABI has rsp 8 below a 16-byte boundary on function entry. */
        .rsp = AGENTIC_PD_STACK_ADDR + AGENTIC_PD_STACK_PAGES * AGENTIC_PAGE_SIZE - 8,
    };
    boot_require(seL4_TCB_WriteRegisters(pd->tcb, 0, 0, 2, &regs) == seL4_NoError,
                 "set entry point");
}

struct boot_pd boot_create_pd(const char *elf, seL4_CPtr fault_slot, seL4_Word priority)
{
    struct boot_pd pd = {
        .tcb = boot_alloc_object(seL4_TCBObject, 0),
        .vspace = boot_alloc_object(seL4_X64_PML4Object, 0),
        .cnode = boot_alloc_object(seL4_CapTableObject, AGENTIC_PD_CNODE_BITS),
    };
    boot_require(seL4_X86_ASIDPool_Assign(seL4_CapInitThreadASIDPool, pd.vspace) == seL4_NoError,
                 "assign address space id");

    seL4_CPtr pdpt = boot_alloc_object(seL4_X86_PDPTObject, seL4_PDPTBits);
    seL4_CPtr dir = boot_alloc_object(seL4_X86_PageDirectoryObject, seL4_PageDirBits);
    boot_require(seL4_X86_PDPT_Map(pdpt, pd.vspace, 0, seL4_X86_Default_VMAttributes)
                 == seL4_NoError, "map PDPT");
    boot_require(seL4_X86_PageDirectory_Map(dir, pd.vspace, 0, seL4_X86_Default_VMAttributes)
                 == seL4_NoError, "map page directory");
    map_page_table(pd.vspace, AGENTIC_PD_IMAGE_ADDR);
    map_page_table(pd.vspace, AGENTIC_PD_STACK_ADDR);
    map_page_table(pd.vspace, AGENTIC_PD_GRANT_ADDR);

    for (seL4_Word i = 0; i < AGENTIC_PD_STACK_PAGES; i++) {
        map_page(boot_alloc_object(seL4_X86_4K, seL4_PageBits), pd.vspace,
                 AGENTIC_PD_STACK_ADDR + i * AGENTIC_PAGE_SIZE, true);
    }
    seL4_CPtr ipc = boot_alloc_object(seL4_X86_4K, seL4_PageBits);
    map_page(ipc, pd.vspace, AGENTIC_PD_IPC_ADDR, true);

    seL4_Word guard = seL4_CNode_CapData_new(0, seL4_WordBits - AGENTIC_PD_CNODE_BITS).words[0];
    boot_require(seL4_TCB_Configure(pd.tcb, fault_slot, pd.cnode, guard, pd.vspace, 0,
                                    AGENTIC_PD_IPC_ADDR, ipc) == seL4_NoError, "configure thread");
    boot_require(seL4_TCB_SetPriority(pd.tcb, seL4_CapInitThreadTCB, priority) == seL4_NoError,
                 "set priority");
    load_elf(&pd, elf);
    return pd;
}

void boot_give_cap(const struct boot_pd *pd, seL4_Word slot, seL4_CPtr cap,
                   seL4_CapRights_t rights, seL4_Word badge)
{
    seL4_Error err = badge
        ? seL4_CNode_Mint(pd->cnode, slot, AGENTIC_PD_CNODE_BITS, seL4_CapInitThreadCNode, cap,
                          seL4_WordBits, rights, badge)
        : seL4_CNode_Copy(pd->cnode, slot, AGENTIC_PD_CNODE_BITS, seL4_CapInitThreadCNode, cap,
                          seL4_WordBits, rights);
    boot_require(err == seL4_NoError, "give capability to domain");
}

void boot_map_static(const struct boot_pd *pd, seL4_CPtr frame, seL4_Word address)
{
    /* A frame capability holds one mapping, so each needs its own copy. */
    seL4_CPtr copy = boot_alloc_slot();
    boot_require(seL4_CNode_Copy(seL4_CapInitThreadCNode, copy, seL4_WordBits,
                                 seL4_CapInitThreadCNode, frame, seL4_WordBits,
                                 seL4_ReadWrite) == seL4_NoError, "copy buffer capability");
    map_page(copy, pd->vspace, address, true);
}

void boot_start_pd(const struct boot_pd *pd, seL4_Word argument)
{
    seL4_UserContext regs;
    seL4_Word count = sizeof(regs) / sizeof(seL4_Word);
    boot_require(seL4_TCB_ReadRegisters(pd->tcb, 0, 0, count, &regs) == seL4_NoError,
                 "read registers");
    regs.rdi = argument;
    boot_require(seL4_TCB_WriteRegisters(pd->tcb, 1, 0, count, &regs) == seL4_NoError,
                 "start domain");
}

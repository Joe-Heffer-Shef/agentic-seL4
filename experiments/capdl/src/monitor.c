/*
 * Plays the monitor in a system that the capDL loader started. Each line says whether the
 * loader leaves what the sandbox's monitor (sandbox/monitor/src/platform_sel4.c) needs.
 */

#include <stdbool.h>
#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/console.h>

#include "layout.h"

static volatile seL4_Word *const status = (seL4_Word *)STATUS_VADDR;
static volatile seL4_Word *const buffer = (seL4_Word *)BUFFER_VADDR;

static void result(const char *name, seL4_Word value)
{
    printf("result %s: %lu\n", name, (unsigned long)value);
}

static bool map_for_client(void)
{
#ifdef CONFIG_ARCH_ARM
    return seL4_ARM_Page_Map(MONITOR_CLIENT_FRAME, MONITOR_CLIENT_VSPACE, BUFFER_VADDR,
                             seL4_AllRights,
                             seL4_ARM_Default_VMAttributes | seL4_ARM_ExecuteNever)
           == seL4_NoError;
#else
    return seL4_X86_Page_Map(MONITOR_CLIENT_FRAME, MONITOR_CLIENT_VSPACE, BUFFER_VADDR,
                             seL4_AllRights, seL4_X86_Default_VMAttributes)
           == seL4_NoError;
#endif
}

static bool unmap_from_client(void)
{
#ifdef CONFIG_ARCH_ARM
    return seL4_ARM_Page_Unmap(MONITOR_CLIENT_FRAME) == seL4_NoError;
#else
    return seL4_X86_Page_Unmap(MONITOR_CLIENT_FRAME) == seL4_NoError;
#endif
}

/* Copying from slot 0, which is empty, never does anything, and the kernel looks at the
 * destination first. */
static bool is_full(seL4_CPtr cnode, seL4_Word slot, seL4_Uint8 depth)
{
    return seL4_CNode_Copy(cnode, slot, depth, MONITOR_CNODE, 0, seL4_WordBits, seL4_NoRights)
           == seL4_DeleteFirst;
}

static seL4_Word count_slots(seL4_CPtr cnode, seL4_Uint8 depth)
{
    seL4_Word full = 0;
    for (seL4_CPtr slot = 1; slot < (1ul << CSPACE_BITS); slot++) {
        full += is_full(cnode, slot, depth);
    }
    return full;
}

/* As the monitor's grant does it: a badged copy that stays here, and its child. */
static bool give_tool(void)
{
    return seL4_CNode_Mint(MONITOR_CNODE, MONITOR_INTERMEDIATE, seL4_WordBits, MONITOR_CNODE,
                           MONITOR_TOOL, seL4_WordBits, seL4_AllRights, TOOL_BADGE)
               == seL4_NoError
           && seL4_CNode_Copy(MONITOR_CLIENT_CNODE, CLIENT_TOOL, CSPACE_BITS, MONITOR_CNODE,
                              MONITOR_INTERMEDIATE, seL4_WordBits,
                              seL4_CapRights_new(1, 0, 0, 1))
                  == seL4_NoError;
}

static void reply(void)
{
    seL4_Reply(seL4_MessageInfo_new(0, 0, 0, 0));
}

int main(void)
{
    seL4_Word badge = 0;

    agentic_console_open(CONSOLE_VADDR);
    printf("monitor: started\n");
    result("S1 the client ran before the monitor", status[0]);
    result("S2 capabilities that the monitor holds", count_slots(MONITOR_CNODE, seL4_WordBits));
    result("S3 capabilities that the client holds", count_slots(MONITOR_CLIENT_CNODE, CSPACE_BITS));

    (void)seL4_Recv(MONITOR_CONTROL, &badge);
    result("E1 the client's call has the badge in the specification", badge == CLIENT_BADGE);
    result("E2 the client's tool slot starts empty",
           !is_full(MONITOR_CLIENT_CNODE, CLIENT_TOOL, CSPACE_BITS));

    buffer[0] = 0xda7a;
    result("F1 the buffer can be mapped without a new page table", map_for_client());
    result("E3 the monitor can give out a badge of its own", give_tool());
    reply();

    (void)seL4_Recv(MONITOR_TOOL, &badge);
    result("E4 a call to the tool has that badge", badge == TOOL_BADGE);
    result("F2 the client reads what the monitor wrote", status[1] == 0xda7a);
    result("F3 the monitor reads what the client wrote", buffer[1] == 0xc11e);
    reply();

    (void)seL4_Recv(MONITOR_CONTROL, &badge);
    result("E5 revoking the monitor's copy works",
           seL4_CNode_Revoke(MONITOR_CNODE, MONITOR_INTERMEDIATE, seL4_WordBits) == seL4_NoError);
    result("E6 and empties the client's slot",
           !is_full(MONITOR_CLIENT_CNODE, CLIENT_TOOL, CSPACE_BITS));
    result("F4 the buffer can be unmapped", unmap_from_client());
    reply();

    seL4_MessageInfo_t info = seL4_Recv(MONITOR_FAULTS, &badge);
    result("F5 the client's next read faults",
           badge == FAULT_BADGE && seL4_MessageInfo_get_label(info) == seL4_Fault_VMFault
               && seL4_GetMR(seL4_VMFault_Addr) == BUFFER_VADDR && status[3] == 0);
    result("T1 the monitor can suspend the client",
           seL4_TCB_Suspend(MONITOR_CLIENT_TCB) == seL4_NoError);
    printf("experiment: done\n");
    (void)seL4_Recv(MONITOR_FAULTS, &badge); /* nobody calls any more */
    return 0;
}

/*
 * Where the specification puts each capability and page. spec.py reads the numbers from
 * here, so every definition has to be `#define NAME number`.
 */

#ifndef CAPDL_LAYOUT_H
#define CAPDL_LAYOUT_H

#define CSPACE_BITS 6

/* The monitor's CSpace. It holds nothing else. The last slot starts empty. */
#define MONITOR_CONTROL 1
#define MONITOR_CLIENT_TCB 2
#define MONITOR_CLIENT_CNODE 3
#define MONITOR_CLIENT_VSPACE 4
#define MONITOR_CLIENT_FRAME 5
#define MONITOR_TOOL 6
#define MONITOR_FAULTS 7
#define MONITOR_CNODE 8
#define MONITOR_INTERMEDIATE 9

/* The client's CSpace. The tool slot starts empty. */
#define CLIENT_CONTROL 1
#define CLIENT_FAULTS 2
#define CLIENT_TOOL 3

#define CLIENT_BADGE 5
#define FAULT_BADGE 9
#define TOOL_BADGE 0x41

/* Both see the status page for good. The client's window for the buffer has no page at
 * first, and shares a page table with the status page. */
#define STATUS_VADDR 0x60000000
#define BUFFER_VADDR 0x60001000
#define IPC_BUFFER_VADDR 0x60100000
#define STACK_VADDR 0x60110000
#define STACK_PAGES 4

#endif /* CAPDL_LAYOUT_H */

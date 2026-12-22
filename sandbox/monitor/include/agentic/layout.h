/*
 * Address-space and CSpace layout of a protection domain.
 *
 * Each region has its own 2 MiB page table, all created before the domain
 * starts, so that a grant never has to allocate memory.
 */

#ifndef AGENTIC_LAYOUT_H
#define AGENTIC_LAYOUT_H

#define AGENTIC_PAGE_SIZE 0x1000ul

/* Program image; matches -Ttext-segment in sandbox/CMakeLists.txt. */
#define AGENTIC_PD_IMAGE_ADDR 0x400000ul

/* Fixed data pages. */
#define AGENTIC_PD_STACK_ADDR 0x600000ul
#define AGENTIC_PD_STACK_PAGES 2ul
#define AGENTIC_PD_IPC_ADDR 0x610000ul
#define AGENTIC_PD_SERVER_ADDR 0x620000ul /* a tool server's own buffer */

/* Buffers granted by the monitor: one page per live grant. */
#define AGENTIC_PD_GRANT_ADDR 0x800000ul

/* A domain's CSpace has 2^AGENTIC_PD_CNODE_BITS slots. */
#define AGENTIC_PD_CNODE_BITS 5

#endif /* AGENTIC_LAYOUT_H */

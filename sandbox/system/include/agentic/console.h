/*
 * Printing on a kernel that does not print, which every verified configuration is. The
 * console is then the board's second UART, driven by the few domains that print. On a
 * kernel that prints, the seL4 libraries use its debug system calls, and this does nothing.
 */

#ifndef AGENTIC_CONSOLE_H
#define AGENTIC_CONSOLE_H

#include <sel4/sel4.h>

/* Where a domain with the console sees its page (agentic_load_console). */
#define CONSOLE_VADDR 0x60510000ul

/* The page that holds UART1, the "mini UART". Section 2.2 of "BCM2711 ARM Peripherals". */
#define CONSOLE_PADDR 0xfe215000ul

#ifdef CONFIG_PRINTING

static inline void agentic_console_open(seL4_Word page)
{
    (void)page;
}

#else

/* Print on the console from now on. Until then, a program's output is dropped. */
void agentic_console_open(seL4_Word page);

#endif

#endif /* AGENTIC_CONSOLE_H */

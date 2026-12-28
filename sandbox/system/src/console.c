/*
 * Standard output on a kernel that does not print (agentic/console.h). It is linked into
 * every program, because without it the seL4 libraries look for a serial port through
 * capabilities that only the root task has, and stop the program.
 */

#include <stddef.h>
#include <stdint.h>

#include <arch_stdio.h>

#include <agentic/console.h>

/* Byte offsets in the page. The boot loader has set the speed. */
#define CONSOLE_DATA 0x40
#define CONSOLE_STATUS 0x54
#define CONSOLE_CAN_SEND (1u << 5)

static seL4_Word console;

static size_t console_write(void *data, size_t count)
{
    const char *text = data;

    for (size_t i = 0; i < count; i++) {
        while ((*(volatile uint32_t *)(console + CONSOLE_STATUS) & CONSOLE_CAN_SEND) == 0) {
        }
        *(volatile uint32_t *)(console + CONSOLE_DATA) = (uint8_t)text[i];
    }
    return count;
}

/* Runs before main. A NULL function drops the output. */
static void __attribute__((constructor)) start_silent(void)
{
    (void)sel4muslcsys_register_stdio_write_fn(NULL);
}

void agentic_console_open(seL4_Word page)
{
    console = page;
    (void)sel4muslcsys_register_stdio_write_fn(console_write);
}

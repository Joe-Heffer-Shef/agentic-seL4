/*
 * Driver for a device that shows when a second has passed. seL4 without MCS gives programs no
 * measure of time.
 *
 *   pc99      the real-time clock, behind two I/O ports, with an interrupt each second
 *   bcm2711   the system timer of the Raspberry Pi 4, behind a page of device memory
 *
 * `clock` is how the caller reaches the device: a capability to the I/O ports on pc99,
 * and the address of the page on bcm2711.
 */

#ifndef AGENTIC_CLOCK_H
#define AGENTIC_CLOCK_H

#include <stdbool.h>
#include <stdint.h>

#include <sel4/sel4.h>

#include <agentic/system.h>

#ifdef CONFIG_PLAT_BCM2711

/* Section 10.2 of "BCM2711 ARM Peripherals". The device can interrupt, but QEMU 10.0 does not
 * connect it to the interrupt controller. So nothing here uses the interrupt, and the domain
 * reads the counter in turn with the agents (CLOCK_POLLED). */
#define CLOCK_POLLED
#define CLOCK_PADDR 0xfe003000ul

/* How a domain reaches the device, if the loader gave it one with this slot. */
#define CLOCK_HANDLE(slot) CLOCK_VADDR

#define CLOCK_COUNT 0x04 /* the low half of the counter, in microseconds */
#define CLOCK_SECOND 1000000u

static uint32_t clock_second; /* when the current one began */

static inline uint32_t clock_count(seL4_Word clock)
{
    return *(volatile uint32_t *)(clock + CLOCK_COUNT);
}

static inline void clock_init(seL4_Word clock)
{
    clock_second = clock_count(clock);
}

/* Has a second passed since the last? If the domain could not run for several, this is true
 * only once for all of them. Otherwise an agent that has kept the clock from running would
 * shorten the time of the next task. */
static inline bool clock_passed(seL4_Word clock)
{
    const uint32_t passed = clock_count(clock) - clock_second;

    if (passed < CLOCK_SECOND) {
        return false;
    }
    clock_second += passed - passed % CLOCK_SECOND;
    return true;
}

#else

#define CLOCK_FIRST_PORT 0x70 /* selects a register, which the next port reads or writes */
#define CLOCK_IRQ_PIN 8

#define CLOCK_HANDLE(slot) (slot)

/* Register numbers, and their bits. */
#define CLOCK_CONTROL 0x0b
#define CLOCK_SET 0x80 /* stops the clock */
#define CLOCK_PERIODIC 0x40
#define CLOCK_ALARM 0x20
#define CLOCK_UPDATED 0x10 /* interrupt after each change of the time */
#define CLOCK_REASON 0x0c  /* reading it allows the next interrupt */

/* These calls fail only for a port outside the capability's range, and both are inside it. */
static inline uint8_t clock_read(seL4_Word clock, uint8_t reg)
{
    (void)seL4_X86_IOPort_Out8(clock, CLOCK_FIRST_PORT, reg);
    return seL4_X86_IOPort_In8(clock, CLOCK_FIRST_PORT + 1).result;
}

/* Has a second passed? This ends the interrupt. */
static inline bool clock_passed(seL4_Word clock)
{
    return (clock_read(clock, CLOCK_REASON) & CLOCK_UPDATED) != 0;
}

/* The other bits say how the date is stored, which is for the firmware to choose. */
static inline void clock_init(seL4_Word clock)
{
    uint8_t control = clock_read(clock, CLOCK_CONTROL);

    control &= (uint8_t) ~(CLOCK_SET | CLOCK_PERIODIC | CLOCK_ALARM);
    (void)seL4_X86_IOPort_Out8(clock, CLOCK_FIRST_PORT, CLOCK_CONTROL);
    (void)seL4_X86_IOPort_Out8(clock, CLOCK_FIRST_PORT + 1, control | CLOCK_UPDATED);
    (void)clock_passed(clock);
}

#endif

#endif /* AGENTIC_CLOCK_H */

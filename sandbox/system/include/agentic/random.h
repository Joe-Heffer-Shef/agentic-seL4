/*
 * Driver for a device that makes random numbers.
 *
 *   pc99      the processor's own instruction, RDRAND, which needs no capability
 *   bcm2711   the RNG200 of the Raspberry Pi 4, behind a page of device memory
 *
 * QEMU 10.0 has nothing at the address of the RNG200, so an image for QEMU's Raspberry Pi uses
 * sandbox/random/src/test_seed.h instead.
 *
 * `random` is how the caller reaches the device: the address of the page on bcm2711.
 */

#ifndef AGENTIC_RANDOM_H
#define AGENTIC_RANDOM_H

#include <stdbool.h>
#include <stdint.h>

#include <sel4/sel4.h>

#include <agentic/system.h>

#ifdef CONFIG_PLAT_BCM2711
#define RANDOM_PADDR 0xfe104000ul
#define RANDOM_HANDLE RANDOM_VADDR

/* The RNG200, as in Linux's drivers/char/hw_random/iproc-rng200.c. */
#define RANDOM_CONTROL 0x00
#define RANDOM_BITS 0x0c      /* how many it has made since it was started */
#define RANDOM_DISCARD 0x10   /* how many to throw away first */
#define RANDOM_DATA 0x20
#define RANDOM_COUNT 0x24     /* how many words can be read, in the low byte */
#define RANDOM_ENABLE 0x1fffu /* one of these bits is on when it runs */
#define RANDOM_RATE (3u << 13)
#define RANDOM_WARM_UP 0x40000u

/* About ten seconds at 100 ns for each read. The RNG200 needs less than one. */
#define RANDOM_LOOKS 100000000u

static inline volatile uint32_t *random_register(seL4_Word random, seL4_Word offset)
{
    return (volatile uint32_t *)(random + offset);
}

static inline void random_init(seL4_Word random)
{
    if ((*random_register(random, RANDOM_CONTROL) & RANDOM_ENABLE) == 0) {
        *random_register(random, RANDOM_DISCARD) = RANDOM_WARM_UP;
        *random_register(random, RANDOM_CONTROL) = RANDOM_RATE | RANDOM_ENABLE;
    }
}

/* False if the device gives nothing. */
static inline bool random_word(seL4_Word random, uint32_t *word)
{
    for (uint32_t looks = 0; looks < RANDOM_LOOKS; looks++) {
        if (*random_register(random, RANDOM_BITS) > 16
            && (*random_register(random, RANDOM_COUNT) & 0xff) != 0) {
            *word = *random_register(random, RANDOM_DATA);
            return true;
        }
    }
    return false;
}

#else

#define RANDOM_HANDLE 0ul

#define RANDOM_TRIES 10u /* as Intel advises. The instruction fails only if it is overused */

static inline void random_init(seL4_Word random)
{
    (void)random;
}

/* False if the processor lacks the instruction or it gives nothing. */
static inline bool random_word(seL4_Word random, uint32_t *word)
{
    uint32_t a = 1, b, c = 0, d;
    unsigned char ok = 0;

    (void)random;
    __asm__ volatile("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
    for (uint32_t i = 0; (c & 1u << 30) != 0 && i < RANDOM_TRIES && ok == 0; i++) {
        __asm__ volatile("rdrand %0; setc %1" : "=r"(*word), "=qm"(ok) : : "cc");
    }
    return ok != 0;
}

#endif

#endif /* AGENTIC_RANDOM_H */

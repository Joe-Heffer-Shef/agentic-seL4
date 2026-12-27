/*
 * random: fills the pages from which the networked tools take their random numbers
 * (agentic/private.h), once at the start, and then does nothing. Each tool has a page of its own.
 * This is a domain of its own because on the Raspberry Pi 4 the numbers come from a device, which
 * the tools should not have. It has a higher priority than the servers, so it has finished before they start.
 *
 * It is trusted with every TLS connection: whoever knows these bytes can read them all.
 */

#include <stdbool.h>

#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/private.h>
#include <agentic/system.h>

#ifdef AGENTIC_TEST_SEED
#include "test_seed.h"
#else
#include <agentic/random.h>
#endif

/* A device that has failed often gives the same word again and again. By chance this happens
 * once in about 17 million starts. */
static bool fill(struct agentic_seed *seed, seL4_Word random)
{
    uint32_t last = 0;

    for (uint32_t i = 0; i < AGENTIC_SEED_BYTES; i += sizeof last) {
        uint32_t word;
        if (!random_word(random, &word) || (i > 0 && word == last)) {
            return false;
        }
        for (uint32_t b = 0; b < sizeof word; b++) {
            seed->bytes[i + b] = (uint8_t)(word >> (8 * b));
        }
        last = word;
    }
    return true;
}

int main(void)
{
    random_init(RANDOM_HANDLE);
    for (uint32_t s = 0; s < AGENTIC_LINK_SERVICES; s++) {
        struct agentic_seed *seed = (struct agentic_seed *)SEED_VADDR(s);
        if (fill(seed, RANDOM_HANDLE)) {
            seed->ready = 1;
        }
    }
    for (;;) {
        seL4_Wait(RANDOM_SLOT_EVENTS, NULL); /* nobody signals it */
    }
}

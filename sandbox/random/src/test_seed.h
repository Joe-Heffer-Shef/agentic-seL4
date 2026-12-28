/*
 * Random numbers for tests, in place of agentic/random.h: the harness writes them into the finished
 * image. This is for QEMU's Raspberry Pi, which has no device for them, and only an image built
 * with AGENTIC_TEST_SEED has it.
 *
 * Such an image is for one run. With the same bytes a second time, whoever recorded the connections
 * of both could work out the keys.
 */

#ifndef TEST_SEED_H
#define TEST_SEED_H

#include <stdbool.h>
#include <stdint.h>

#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/private.h>

#define RANDOM_HANDLE 0ul
#define TEST_SEED_WORDS (AGENTIC_LINK_SERVICES * AGENTIC_SEED_BYTES / 4)

/* evaluation/run_agent.py looks for the magic and replaces the words after it. Until then they
 * are all 0, which random.c refuses. */
struct test_seed {
    char magic[24];
    uint32_t words[TEST_SEED_WORDS];
};
static const volatile struct test_seed test_seed = {.magic = "agentic-test-seed-v1"};

static inline void random_init(seL4_Word random)
{
    (void)random;
}

/* Each word once. False after the last. */
static inline bool random_word(seL4_Word random, uint32_t *word)
{
    static uint32_t used;

    (void)random;
    if (used == TEST_SEED_WORDS) {
        return false;
    }
    *word = test_seed.words[used++];
    return true;
}

#endif /* TEST_SEED_H */

/*
 * Test equipment: makes an image print who holds what, as the kernel sees it, instead of
 * starting. evaluation/capabilities.py reads the output. Only an image that is built with
 * AGENTIC_SNAPSHOT does this, and it needs a debug kernel.
 */

#ifndef AGENTIC_SNAPSHOT_H
#define AGENTIC_SNAPSHOT_H

#include <sel4/sel4.h>

#ifdef AGENTIC_SNAPSHOT

/* Call this for each domain, in the order in which their threads were created. The domain
 * cannot run afterwards. */
void agentic_snapshot_domain(const char *name, seL4_CPtr tcb, seL4_CPtr cnode, seL4_CPtr vspace);

/* Print every domain, without the caller. */
void agentic_snapshot_domains(void);

/* Print the kind of each capability in the caller's first `slots` slots. Does not return. */
void agentic_snapshot_self(seL4_Word slots);

/* Print what kinds of capability the caller's first `slots` slots have, and each one to an
 * endpoint with every right. For what start-up leaves behind. */
void agentic_snapshot_leftovers(seL4_Word slots);

#else

static inline void agentic_snapshot_domain(const char *name, seL4_CPtr tcb, seL4_CPtr cnode,
                                           seL4_CPtr vspace)
{
    (void)name;
    (void)tcb;
    (void)cnode;
    (void)vspace;
}

static inline void agentic_snapshot_domains(void)
{
}

static inline void agentic_snapshot_self(seL4_Word slots)
{
    (void)slots;
}

static inline void agentic_snapshot_leftovers(seL4_Word slots)
{
    (void)slots;
}

#endif

#endif /* AGENTIC_SNAPSHOT_H */

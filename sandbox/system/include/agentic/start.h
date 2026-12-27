/*
 * What the monitor is told when the capDL loader starts it (src/start.c). The loader has
 * created everything, so this says only which capability is in which slot, and what the
 * monitor's core has to know. sandbox/system/capdl/write_spec.py writes the tables from the
 * same description as the specification.
 */

#ifndef AGENTIC_START_H
#define AGENTIC_START_H

#include <stdbool.h>

#include <sel4/sel4.h>

#include <agentic/core.h>

/* For the domain with the same number as the row. The first two are slots of the monitor's
 * CSpace. */
struct agentic_start_domain {
    seL4_CPtr thread;
    seL4_CPtr cnode; /* 0 if the domain can be given no capability to an endpoint */
    seL4_Word entry; /* where its program starts */
};

struct agentic_start_object {
    agentic_kind_t kind;
    agentic_label_t label;
    agentic_label_t clearance;
    agentic_pd_id_t server;
    uint32_t badge_first; /* for agentic_set_badges, or 0 */
    uint32_t badge_last;
    seL4_CPtr endpoint; /* 0 if it has none */
    seL4_CPtr signal;
    seL4_Word box;  /* where the monitor sees the server's mailbox */
    seL4_Word view; /* where the monitor sees a buffer, or 0 */
};

/* Where the monitor can map an object for a domain. */
struct agentic_start_window {
    agentic_object_id_t object;
    agentic_pd_id_t domain;
    seL4_CPtr frame;
    seL4_CPtr vspace;
    seL4_Word vaddr;
    bool for_server; /* the domain is the object's server, and has it from the start */
};

struct agentic_start {
    const struct agentic_start_domain *domains;
    const struct agentic_start_object *objects;
    const struct agentic_start_window *windows;
    uint32_t domain_count;
    uint32_t object_count;
    uint32_t window_count;
    seL4_CPtr control;          /* where requests to the monitor arrive */
    seL4_CPtr first_grant_slot; /* the first of the empty slots for grants */
    uint32_t grant_slot_count;
    seL4_Word flags;     /* where the monitor sees the flags that a harness sets, or 0 */
    uint64_t no_labels; /* the flag with which no object has a label */
    seL4_Word slots; /* the size of the monitor's CSpace */
    seL4_Word held;  /* and how many of its slots are full */
};

extern const struct agentic_start agentic_start;

#endif /* AGENTIC_START_H */

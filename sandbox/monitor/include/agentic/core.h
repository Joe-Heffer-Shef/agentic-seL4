/*
 * State and operations of the capability monitor, without any seL4 calls.
 *
 * core.c decides what to do and platform.h does it. The split lets the policy
 * be compiled and tested on a host against the reference model, and keeps the
 * code that the refinement proof (THM-11) must cover free of kernel calls.
 *
 * For the same proof, keep core.c within the C that the l4v parser documents
 * (tools/c-parser/README.md in l4v): among other things, no address of a local
 * variable, union, goto, static local variable or side effect inside an
 * expression.
 */

#ifndef AGENTIC_CORE_H
#define AGENTIC_CORE_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/monitor.h>

/* Placeholder limits. Slot numbers and badges are never reused, so these also
 * limit how many a system can issue in its lifetime. */
#define AGENTIC_MAX_PDS 16u
#define AGENTIC_MAX_OBJECTS 32u
#define AGENTIC_MAX_SLOTS 64u    /* for each holder */
#define AGENTIC_MAX_BADGE 255u   /* for each endpoint; badge 0 is not valid */

#define AGENTIC_RIGHTS_ALL                                                    \
    ((uint32_t)(AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE | AGENTIC_RIGHT_CALL \
                | AGENTIC_RIGHT_GRANT))
#define AGENTIC_LABEL_ALL (~(agentic_label_t)0)
#define AGENTIC_NO_SERVER UINT32_MAX

typedef enum agentic_kind {
    AGENTIC_KIND_BUFFER,
    AGENTIC_KIND_STORE,
    AGENTIC_KIND_TOOL,
    AGENTIC_KIND_SANITISER,
} agentic_kind_t;

/* An object as a table describes it: what agentic_set_up is told about it. */
struct agentic_object_setup {
    agentic_kind_t kind;
    agentic_label_t label;
    agentic_label_t clearance;
    agentic_pd_id_t server;
    uint32_t badge_first; /* 0 if no badge selects it */
    uint32_t badge_last;
};

struct agentic_object {
    agentic_kind_t kind;
    agentic_label_t label;
    agentic_label_t clearance;    /* AGENTIC_LABEL_ALL admits everything */
    agentic_pd_id_t server;       /* AGENTIC_NO_SERVER if there is none */
    bool mapped[AGENTIC_MAX_PDS];
    bool badge_used[AGENTIC_MAX_BADGE + 1u];
    uint32_t badge_first;         /* badges with which the server uses this buffer */
    uint32_t badge_last;          /* badge_first is 0 if there are none */
};

struct agentic_cap {
    bool live;
    agentic_object_id_t object;
    uint32_t rights;
    uint32_t issued;              /* unchanged by a cut-off */
    uint32_t badge;               /* 0 if the object is not an endpoint */
};

struct agentic_pd {
    agentic_label_t taint;
    uint32_t suspensions;         /* nesting depth; runs again at 0 */
    bool failed;                  /* a clean-up step failed: never resumed */
    uint32_t slots;               /* capabilities ever issued */
    struct agentic_cap caps[AGENTIC_MAX_SLOTS + 1u]; /* indexed by slot; 0 unused */
};

struct agentic_monitor {
    uint32_t pd_count;
    uint32_t object_count;
    struct agentic_pd pds[AGENTIC_MAX_PDS];
    struct agentic_object objects[AGENTIC_MAX_OBJECTS];
};

/* `value` is the slot or taint named beside each request in monitor.h. */
struct agentic_reply {
    agentic_status_t status;
    uint64_t value;
};

/* Set-up, called before any domain runs. Each returns false if a table is full
 * or an argument is not valid. Identifiers are given in order from 0. */
void agentic_init(struct agentic_monitor *m);
bool agentic_add_pd(struct agentic_monitor *m);
bool agentic_add_object(struct agentic_monitor *m, agentic_kind_t kind, agentic_label_t label,
                        agentic_label_t clearance, agentic_pd_id_t server);
/* A tool server finds a client's buffer from the badge of a request. Say which badges
 * select this buffer, so that no other domain is given one of them. */
bool agentic_set_badges(struct agentic_monitor *m, agentic_object_id_t object, uint32_t first,
                        uint32_t last);

/* All of the above in one call. `labels` is false for a system without labels, which is
 * for measurements only. Returns false if any part was refused. */
bool agentic_set_up(struct agentic_monitor *m, uint32_t pd_count,
                    const struct agentic_object_setup *objects, uint32_t object_count, bool labels);

struct agentic_reply agentic_grant(struct agentic_monitor *m, agentic_pd_id_t holder,
                                   agentic_object_id_t object, uint32_t rights);
struct agentic_reply agentic_mint(struct agentic_monitor *m, agentic_pd_id_t holder,
                                  agentic_object_id_t object, uint32_t rights, uint64_t badge);
struct agentic_reply agentic_narrow(struct agentic_monitor *m, agentic_pd_id_t holder,
                                    uint32_t slot, uint32_t rights);
struct agentic_reply agentic_revoke(struct agentic_monitor *m, agentic_pd_id_t holder,
                                    uint32_t slot);
struct agentic_reply agentic_taint(struct agentic_monitor *m, agentic_pd_id_t holder,
                                   agentic_label_t labels);
struct agentic_reply agentic_declassify(struct agentic_monitor *m, agentic_pd_id_t holder,
                                        agentic_object_id_t object, uint64_t badge);

/* Decode and run one request. `args` holds `count` message registers in the
 * order that monitor.h gives beside each operation. */
struct agentic_reply agentic_dispatch(struct agentic_monitor *m, uint64_t op, const uint64_t *args,
                                      uint32_t count);

#endif /* AGENTIC_CORE_H */

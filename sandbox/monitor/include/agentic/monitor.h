/*
 * Control interface of the Agentic-seL4 capability monitor.
 *
 * The supervisor (policy engine) sends these requests to the monitor over an
 * seL4 endpoint. Agents and tool servers hold no capability to this endpoint.
 * The label of the IPC message is the operation; arguments travel in message
 * registers in the order given beside each operation.
 *
 * This header is the contract between the seL4 implementation and the
 * reference model in sandbox/model. The operation names must match
 * agentic_model.OPERATIONS; scripts/test.sh checks this and compiles the
 * header with -Wall -Werror.
 *
 * Status: draft. sandbox/monitor/src implements GRANT and REVOKE for memory
 * buffers; every other label is answered with AGENTIC_BAD_REQUEST.
 */

#ifndef AGENTIC_MONITOR_H
#define AGENTIC_MONITOR_H

#include <stdint.h>

/* Request labels. */
typedef enum agentic_op {
    AGENTIC_OP_GRANT = 1,      /* holder, object, rights    -> slot, address */
    AGENTIC_OP_MINT = 2,       /* holder, object, rights, badge    -> slot  */
    AGENTIC_OP_NARROW = 3,     /* holder, slot, rights                      */
    AGENTIC_OP_REVOKE = 4,     /* holder, slot                              */
    AGENTIC_OP_TAINT = 5,      /* holder, label set                -> taint */
    AGENTIC_OP_DECLASSIFY = 6, /* holder, sanitiser, badge         -> slot  */
} agentic_op_t;

/* Abstract rights, as in the reference model. The implementation maps them
 * onto seL4_CapRights_t for the object type concerned. */
typedef enum agentic_right {
    AGENTIC_RIGHT_READ = 1u << 0,
    AGENTIC_RIGHT_WRITE = 1u << 1,
    AGENTIC_RIGHT_CALL = 1u << 2,
    AGENTIC_RIGHT_GRANT = 1u << 3,
} agentic_right_t;

/* Reply status, returned in the first message register. Results follow it in
 * the order given beside each operation.
 *
 * A slot is a number the monitor chooses for a capability it has issued. It is
 * never reused, so a stale slot cannot name a later grant. The address is where
 * a granted buffer is mapped in the holder's address space. */
typedef enum agentic_status {
    AGENTIC_OK = 0,
    AGENTIC_DENIED = 1,         /* policy refused the request               */
    AGENTIC_NO_SUCH_OBJECT = 2,
    AGENTIC_NO_SUCH_SLOT = 3,
    AGENTIC_BAD_RIGHTS = 4,     /* unknown bits, or narrow adding rights     */
    AGENTIC_BADGE_IN_USE = 5,
    AGENTIC_CLEANUP_FAILED = 6, /* revocation could not restore a clean state */
    AGENTIC_NO_SUCH_HOLDER = 7,
    AGENTIC_NO_RESOURCES = 8,   /* the monitor's tables are full              */
    AGENTIC_BAD_REQUEST = 9,    /* operation not implemented, or arguments missing */
} agentic_status_t;

/* A label set: one bit per confidentiality category. Join is bitwise OR. */
typedef uint64_t agentic_label_t;

/* Identifiers the system description assigns to protection domains and
 * objects. */
typedef uint32_t agentic_pd_id_t;
typedef uint32_t agentic_object_id_t;

#endif /* AGENTIC_MONITOR_H */

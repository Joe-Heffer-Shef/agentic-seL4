/*
 * credential-store: Labelled secrets.
 *
 * Delivers credentials solely through the caller's LABEL_CREDENTIALS per-client
 * shared buffer (never in reply registers), so reading always requires a
 * labelled buffer grant that taints the reader immediately. Trusted for secret
 * isolation and labelling, and counted in metric P3.
 *
 * Tainted and untainted clients can both call this server, so nothing in a reply may
 * depend on what another client did. The number of held calls does, so it goes through
 * the labelled buffer too, and no client can end another's held call.
 */

#include <agentic/credential_store.h>
#include <agentic/tool.h>

/* AKIAIOSFODNN7EXAMPLE and AKIA1234567890ABCDEF. The characters are listed one by one, because the
 * C parser of the proofs in proofs/calls/ does not read strings. */
#define CREDENTIAL_COUNT 2u
static const uint8_t credentials[CREDENTIAL_COUNT][AGENTIC_CRED_LEN] = {
    {'A', 'K', 'I', 'A', 'I', 'O', 'S', 'F', 'O', 'D',
     'N', 'N', '7', 'E', 'X', 'A', 'M', 'P', 'L', 'E'},
    {'A', 'K', 'I', 'A', '1', '2', '3', '4', '5', '6',
     '7', '8', '9', '0', 'A', 'B', 'C', 'D', 'E', 'F'},
};

/* How much of the buffer each delivery overwrites. */
#define DELIVERY_BYTES 32u

static bool held_active[AGENTIC_TOOL_CLIENTS];

/* Put labelled data in the caller's buffer, and say so in the reply. */
static void deliver(uint64_t badge, const uint8_t *data, size_t length,
                    struct agentic_tool_reply *reply)
{
    if (agentic_tool_put(badge, data, length, DELIVERY_BYTES)) {
        struct agentic_tool_reply delivered = {AGENTIC_TOOL_OK, length, AGENTIC_CRED_LABEL, 0};
        *reply = delivered;
    }
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_CRED_OP_BITS) - 1u);
    uint64_t id = arg >> AGENTIC_CRED_OP_BITS;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_CRED_GET && id < CREDENTIAL_COUNT) {
        deliver(badge, credentials[id], AGENTIC_CRED_LEN, reply);
    } else if (op == AGENTIC_CRED_HOLD && id < CREDENTIAL_COUNT) {
        held_active[badge] = true;
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op == AGENTIC_CRED_WAITING) {
        uint8_t count = 0; /* a held call blocks its client, so far fewer than 256 */
        for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
            count += held_active[b];
        }
        deliver(badge, &count, sizeof count, reply);
    }
}

static bool drain(uint64_t badge)
{
    (void)badge;
    return true;
}

static bool abort_client(uint64_t badge)
{
    held_active[badge] = false;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = AGENTIC_TOOL_NAME("credential-store"),
    .handle = handle,
    .drain = drain,
    .abort = abort_client,
};

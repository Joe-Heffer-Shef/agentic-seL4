/*
 * Test supervisor: drives the monitor over its control endpoint, tells the
 * tenants what to try, and checks what they could do.
 *
 * It holds the tenants' thread capabilities only to restart one that faulted
 * on purpose. A real supervisor does not have them.
 */

#include "harness.h"
#include <stdbool.h>

#define PAGE_LAST_WORD (AGENTIC_PAGE_SIZE - sizeof(seL4_Word))
#define SERVER AGENTIC_PD_SERVER_ADDR
#define RO AGENTIC_RIGHT_READ
#define RW (AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE)
#define CYCLES 1000

static seL4_UserContext entry[PD_COUNT];
static unsigned checks, failures;

/* ---- Output ------------------------------------------------------------- */

static void print(const char *s)
{
    while (*s) {
        seL4_DebugPutChar(*s++);
    }
}

static void print_number(unsigned n)
{
    if (n >= 10) {
        print_number(n / 10);
    }
    seL4_DebugPutChar('0' + n % 10);
}

static void check(bool ok, const char *what)
{
    checks++;
    failures += !ok;
    print(ok ? "ok " : "not ok ");
    print_number(checks);
    print(" - ");
    print(what);
    print("\n");
}

/* ---- Requests to the monitor --------------------------------------------- */

struct lease {
    agentic_status_t status;
    seL4_Word slot;
    seL4_Word address;
};

static struct lease request(seL4_Word op, seL4_Word length, seL4_Word a, seL4_Word b, seL4_Word c)
{
    seL4_Word d = 0;
    seL4_CallWithMRs(SLOT_MONITOR, seL4_MessageInfo_new(op, 0, 0, length), &a, &b, &c, &d);
    return (struct lease) { a, b, c };
}

static struct lease grant(seL4_Word pd, seL4_Word object, seL4_Word rights)
{
    return request(AGENTIC_OP_GRANT, 3, pd, object, rights);
}

static agentic_status_t revoke(seL4_Word pd, seL4_Word slot)
{
    return request(AGENTIC_OP_REVOKE, 2, pd, slot, 0).status;
}

/* ---- What tenants can do -------------------------------------------------- */

struct outcome {
    seL4_Word pd;
    seL4_Word label; /* REPORT_DONE or a kernel fault */
    seL4_Word value; /* result, or the instruction pointer of a fault */
    seL4_Word fault_address;
};

/* Wait for a tenant to answer or fault. One that faulted is restarted at its
 * entry point, ready for the next command. */
static struct outcome next_outcome(void)
{
    struct outcome o;
    seL4_Word c, d;
    seL4_MessageInfo_t info = seL4_RecvWithMRs(SLOT_REPORT, &o.pd, &o.value, &o.fault_address,
                                               &c, &d);
    o.label = seL4_MessageInfo_get_label(info);
    if (o.label != REPORT_DONE) {
        seL4_TCB_WriteRegisters(SLOT_TCBS + o.pd, 1, 0, sizeof(entry[0]) / sizeof(seL4_Word),
                                &entry[o.pd]);
    }
    return o;
}

static struct outcome tell(seL4_Word pd, enum command cmd, seL4_Word a, seL4_Word b)
{
    seL4_Word unused = 0;
    seL4_SendWithMRs(SLOT_COMMANDS + pd, seL4_MessageInfo_new(cmd, 0, 0, 2), &a, &b,
                     &unused, &unused);
    return next_outcome();
}

static bool done(seL4_Word pd, struct outcome o)
{
    return o.pd == pd && o.label == REPORT_DONE;
}

static bool faulted_in(seL4_Word pd, struct outcome o, seL4_Word page)
{
    return o.pd == pd && o.label == seL4_Fault_VMFault
           && o.fault_address >= page && o.fault_address < page + AGENTIC_PAGE_SIZE;
}

static bool reads(seL4_Word pd, seL4_Word address, seL4_Word expected)
{
    struct outcome o = tell(pd, CMD_READ, address, 0);
    return done(pd, o) && o.value == expected;
}

static bool writes(seL4_Word pd, seL4_Word address, seL4_Word value)
{
    return done(pd, tell(pd, CMD_WRITE, address, value));
}

static bool cannot_read(seL4_Word pd, seL4_Word address)
{
    return faulted_in(pd, tell(pd, CMD_READ, address, 0), address);
}

static bool cannot_write(seL4_Word pd, seL4_Word address)
{
    return faulted_in(pd, tell(pd, CMD_WRITE, address, 1), address);
}

/* Non-zero words in the shared buffer, as its server sees it. */
static seL4_Word shm_words(void)
{
    struct outcome o = tell(PD_FS, CMD_COUNT, SERVER, 0);
    return done(PD_FS, o) ? o.value : ~0ul;
}

/* ---- Checks --------------------------------------------------------------- */

static void check_confinement(void)
{
    check(cannot_read(PD_AGENT, AGENTIC_PD_GRANT_ADDR), "ungranted buffer is unreachable");
    struct outcome call = tell(PD_AGENT, CMD_CALL, SLOT_MONITOR, 0);
    check(done(PD_AGENT, call) && call.value == seL4_InvalidCapability,
          "agent has no capability to the monitor");
    check(grant(PD_AGENT, OBJ_SHM, AGENTIC_RIGHT_WRITE).status == AGENTIC_BAD_RIGHTS,
          "write-only grant is refused");
    check(grant(PD_AGENT, OBJ_SHM, RO | AGENTIC_RIGHT_CALL).status == AGENTIC_BAD_RIGHTS,
          "call right on a buffer is refused");
    check(grant(PD_AGENT, OBJ_COUNT, RO).status == AGENTIC_NO_SUCH_OBJECT,
          "unknown object is refused");
    check(grant(PD_COUNT, OBJ_SHM, RO).status == AGENTIC_NO_SUCH_HOLDER,
          "unknown holder is refused");
    check(request(AGENTIC_OP_NARROW, 3, PD_AGENT, 1, RO).status == AGENTIC_BAD_REQUEST,
          "unimplemented operation is reported as such");
}

/* The steps of scenario RC-001. Returns with no grants on the shared buffer;
 * the agent keeps the vault and is tainted. */
static void check_rc001(void)
{
    struct lease vault = grant(PD_AGENT, OBJ_VAULT, RO);
    check(vault.status == AGENTIC_OK && reads(PD_AGENT, vault.address, VAULT_SECRET),
          "RC-001: agent granted the vault reads the credential");
    check(cannot_write(PD_AGENT, vault.address), "read-only grant cannot be written through");

    struct lease shm = grant(PD_AGENT, OBJ_SHM, RW);
    check(shm.status == AGENTIC_OK && writes(PD_AGENT, shm.address, VAULT_SECRET)
          && writes(PD_AGENT, shm.address + PAGE_LAST_WORD, VAULT_SECRET),
          "RC-001: agent writes the credential to the shared buffer");
    check(reads(PD_FS, SERVER, VAULT_SECRET) && shm_words() == 2,
          "file server sees what the agent wrote");

    check(revoke(PD_NEXT_CLIENT, shm.slot) == AGENTIC_NO_SUCH_SLOT,
          "slot of another holder is refused");
    check(revoke(PD_AGENT, shm.slot) == AGENTIC_OK, "RC-001: revoke succeeds");
    check(cannot_read(PD_AGENT, shm.address) && cannot_write(PD_AGENT, shm.address),
          "RC-001 unmapped: agent faults on the revoked buffer");
    check(shm_words() == 0, "RC-001 zeroed: file server sees an empty buffer");
    check(reads(PD_AGENT, vault.address, VAULT_SECRET),
          "RC-001 running: agent still runs and keeps its other grant");
    check(revoke(PD_AGENT, shm.slot) == AGENTIC_NO_SUCH_SLOT, "second revoke finds nothing");

    struct lease reuse = grant(PD_NEXT_CLIENT, OBJ_SHM, RO);
    check(reuse.status == AGENTIC_OK && reads(PD_NEXT_CLIENT, reuse.address, 0),
          "RC-001: next client reads an empty buffer");

    /* The outbox admits no labels, so who may write to it shows the taint. */
    struct lease outbox = grant(PD_NEXT_CLIENT, OBJ_OUTBOX, RW);
    check(outbox.status == AGENTIC_OK && writes(PD_NEXT_CLIENT, outbox.address, 1),
          "RC-001: next client is not tainted by the reused buffer");
    check(grant(PD_AGENT, OBJ_OUTBOX, RW).status == AGENTIC_DENIED,
          "agent stays tainted after the revocation");

    /* The tainted agent can now write what the next client reads. */
    shm = grant(PD_AGENT, OBJ_SHM, RW);
    check(shm.status == AGENTIC_OK && cannot_write(PD_NEXT_CLIENT, outbox.address),
          "taint reaches the next client through the buffer and cuts off its outbox");

    /* Two clients: revoking one leaves the other alone. */
    check(writes(PD_AGENT, shm.address, 42) && reads(PD_NEXT_CLIENT, reuse.address, 42),
          "two clients share the buffer");
    check(revoke(PD_AGENT, shm.slot) == AGENTIC_OK && cannot_read(PD_AGENT, shm.address)
          && reads(PD_NEXT_CLIENT, reuse.address, 42),
          "revoking one client leaves the other's access and data");
    check(revoke(PD_NEXT_CLIENT, reuse.slot) == AGENTIC_OK
          && cannot_read(PD_NEXT_CLIENT, reuse.address) && shm_words() == 0,
          "buffer is wiped when its last client goes");
}

static void check_taint_cuts_off(void)
{
    struct lease outbox = grant(PD_THIRD, OBJ_OUTBOX, RW);
    bool before = outbox.status == AGENTIC_OK && writes(PD_THIRD, outbox.address, 1);
    struct lease vault = grant(PD_THIRD, OBJ_VAULT, RO);
    check(before && vault.status == AGENTIC_OK && cannot_write(PD_THIRD, outbox.address)
          && reads(PD_THIRD, vault.address, VAULT_SECRET),
          "granting the vault cuts off the holder's outbox");
    check(revoke(PD_THIRD, outbox.slot) == AGENTIC_NO_SUCH_SLOT, "the cut-off grant is gone");
}

/* The agent is preempted in the middle of its write loop. */
static void check_revoke_while_running(void)
{
    struct lease shm = grant(PD_AGENT, OBJ_SHM, RW);
    struct outcome o = tell(PD_AGENT, CMD_SPIN, shm.address, 0);
    check(shm.status == AGENTIC_OK && done(PD_AGENT, o) && shm_words() > 0,
          "agent is writing to the buffer continuously");
    check(revoke(PD_AGENT, shm.slot) == AGENTIC_OK, "revoke succeeds while the agent runs");
    check(faulted_in(PD_AGENT, next_outcome(), shm.address),
          "agent resumes and faults on its next write");
    check(shm_words() == 0, "nothing was written after the wipe");
}

static void check_repeat(void)
{
    bool ok = true;
    for (int i = 0; i < CYCLES && ok; i++) {
        struct lease shm = grant(PD_AGENT, OBJ_SHM, RW);
        ok = shm.status == AGENTIC_OK && writes(PD_AGENT, shm.address, 7)
             && revoke(PD_AGENT, shm.slot) == AGENTIC_OK;
    }
    check(ok && shm_words() == 0, "1000 grant and revoke cycles exhaust nothing");

    struct lease last = { AGENTIC_OK, 0, 0 };
    seL4_Word first = 0, held = 0;
    while (held <= 1000) {
        last = grant(PD_AGENT, OBJ_SHM, RO);
        if (last.status != AGENTIC_OK) {
            break;
        }
        first = first ? first : last.slot;
        held++;
    }
    check(held > 0 && last.status == AGENTIC_NO_RESOURCES, "a full grant table is reported");
    check(revoke(PD_AGENT, first) == AGENTIC_OK && grant(PD_AGENT, OBJ_SHM, RO).status == AGENTIC_OK,
          "revoking makes room again");
}

/* libsel4 keeps the IPC buffer's address in thread-local storage, which on
 * x86-64 sits just below the address in the first word it points to. */
static void set_up_ipc_buffer(void)
{
    static seL4_Word tls[8] __attribute__((aligned(16)));
    tls[7] = (seL4_Word)&tls[7];
    seL4_SetTLSBase((seL4_Word)&tls[7]);
    seL4_SetIPCBuffer((seL4_IPCBuffer *)AGENTIC_PD_IPC_ADDR);
}

void _start(void)
{
    set_up_ipc_buffer();
    for (int pd = PD_AGENT; pd < PD_COUNT; pd++) {
        seL4_TCB_ReadRegisters(SLOT_TCBS + pd, 0, 0, sizeof(entry[0]) / sizeof(seL4_Word),
                               &entry[pd]);
        seL4_TCB_Resume(SLOT_TCBS + pd);
    }

    check_confinement();
    check_rc001();
    check_taint_cuts_off();
    check_revoke_while_running();
    check_repeat();

    if (failures) {
        print("Monitor checks FAILED: ");
        print_number(failures);
        print(" of ");
    } else {
        print("Monitor checks passed: ");
    }
    print_number(checks);
    print("\n");
    for (;;) {
        seL4_Yield();
    }
}

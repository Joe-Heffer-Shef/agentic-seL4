/* What the test system's root task and its protection domains agree on. */

#ifndef HARNESS_H
#define HARNESS_H

#include <agentic/layout.h>
#include <agentic/monitor.h>
#include <sel4/sel4.h>

enum { PD_SUPERVISOR, PD_AGENT, PD_NEXT_CLIENT, PD_THIRD, PD_FS, PD_COUNT };
enum { OBJ_VAULT, OBJ_SHM, OBJ_OUTBOX, OBJ_COUNT };

#define LABEL_CREDENTIALS 1ul
#define CLEARANCE_ANY (~0ul)
#define CLEARANCE_NONE 0ul

#define VAULT_SECRET 0x5ec2e7c0de5ec2e7ul

/* CSpace slots. Tenants are every domain except the supervisor. */
#define SLOT_REPORT 1  /* endpoint to the supervisor; also the fault endpoint */
#define SLOT_COMMAND 2 /* tenant: commands from the supervisor */
#define SLOT_MONITOR 3 /* supervisor only: the monitor's control endpoint */
#define SLOT_COMMANDS 8 /* supervisor: command endpoint of domain n at 8 + n */
#define SLOT_TCBS 16    /* supervisor: thread of domain n at 16 + n */

/* Commands to a tenant. Each is answered on SLOT_REPORT unless it faults. */
enum command {
    CMD_READ = 1, /* address         -> word    */
    CMD_WRITE,    /* address, value             */
    CMD_COUNT,    /* address         -> non-zero words in the page */
    CMD_SPIN,     /* address: report once running, then write until stopped */
    CMD_CALL,     /* slot: send a revoke request -> label of the reply */
};

/* Label of a tenant's answer. Kernel fault labels are all below this. */
#define REPORT_DONE 0x100

#endif /* HARNESS_H */

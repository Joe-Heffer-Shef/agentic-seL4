/*
 * The test system: creates the protection domains and buffers of scenario
 * RC-001 with a few extras, registers them with the monitor and becomes the
 * monitor. supervisor.c then runs the checks.
 */

#include <agentic/system.h>
#include <sel4runtime.h>
#include "harness.h"
#include "probe.h"

extern const char supervisor_elf[], tenant_elf[];

/* The monitor runs at the initial thread's priority, above all of these. */
#define PRIORITY_SUPERVISOR 200
#define PRIORITY_SERVER 150
#define PRIORITY_CLIENT 100

static volatile seL4_Word *add_buffer(agentic_object_id_t id, seL4_CPtr *frame,
                                      agentic_label_t label, agentic_label_t clearance)
{
    volatile seL4_Word *window;
    *frame = boot_alloc_buffer(&window);
    monitor_add_object(id, *frame, window, label, clearance);
    return window;
}

int main(void)
{
    boot_init(sel4runtime_bootinfo());
    probe_derivation();
    monitor_init();

    seL4_CPtr frame, control = boot_alloc_object(seL4_EndpointObject, 0);
    seL4_CPtr report = boot_alloc_object(seL4_EndpointObject, 0);

    struct boot_pd supervisor = boot_create_pd(supervisor_elf, seL4_CapNull, PRIORITY_SUPERVISOR);
    boot_give_cap(&supervisor, SLOT_REPORT, report, seL4_CanRead, 0);
    boot_give_cap(&supervisor, SLOT_MONITOR, control, seL4_AllRights, 0);

    struct boot_pd tenants[PD_COUNT];
    for (int id = PD_AGENT; id < PD_COUNT; id++) {
        seL4_CPtr command = boot_alloc_object(seL4_EndpointObject, 0);
        tenants[id] = boot_create_pd(tenant_elf, SLOT_REPORT,
                                     id == PD_FS ? PRIORITY_SERVER : PRIORITY_CLIENT);
        /* The kernel sends faults as calls, which needs the grant right. */
        boot_give_cap(&tenants[id], SLOT_REPORT, report, seL4_AllRights, id);
        boot_give_cap(&tenants[id], SLOT_COMMAND, command, seL4_CanRead, 0);
        boot_give_cap(&supervisor, SLOT_COMMANDS + id, command, seL4_CanWrite, 0);
        boot_give_cap(&supervisor, SLOT_TCBS + id, tenants[id].tcb, seL4_AllRights, 0);
        monitor_add_pd(id, &tenants[id]);
    }

    *add_buffer(OBJ_VAULT, &frame, LABEL_CREDENTIALS, CLEARANCE_ANY) = VAULT_SECRET;
    add_buffer(OBJ_OUTBOX, &frame, 0, CLEARANCE_NONE);
    add_buffer(OBJ_SHM, &frame, 0, CLEARANCE_ANY);
    boot_map_static(&tenants[PD_FS], frame, AGENTIC_PD_SERVER_ADDR);

    boot_print("Monitor started\n");
    boot_start_pd(&supervisor, 0);
    monitor_serve(control);
}

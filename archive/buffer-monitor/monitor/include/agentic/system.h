/*
 * Interface between the system description (which protection domains and
 * objects exist) and the trusted code that builds and then guards them.
 *
 * Everything declared here runs in the root task. Protection domains never see
 * it: they reach the monitor only through the IPC interface in monitor.h, and
 * only if they are given a capability to its endpoint.
 */

#ifndef AGENTIC_SYSTEM_H
#define AGENTIC_SYSTEM_H

#include <agentic/layout.h>
#include <agentic/monitor.h>
#include <sel4/sel4.h>
#include <stdbool.h>

#define AGENTIC_MAX_PDS 8
#define AGENTIC_MAX_OBJECTS 8
#define AGENTIC_MAX_GRANTS 64

/* ---- boot.c: kernel objects, address spaces and program loading ---------
 *
 * These stop the system if anything fails: a partly built sandbox must not
 * run. */

void boot_init(const seL4_BootInfo *info);
void boot_require(bool ok, const char *what);
void boot_print(const char *text);

/* The next unused slot in the root task's CSpace. */
seL4_CPtr boot_alloc_slot(void);
/* Create a kernel object and return a capability to it. */
seL4_CPtr boot_alloc_object(seL4_Word type, seL4_Word size_bits);

struct boot_pd {
    seL4_CPtr tcb;
    seL4_CPtr vspace;
    seL4_CPtr cnode;
};

/* Load a static ELF image into a new protection domain with an empty CSpace.
 * It does not run until boot_start_pd. */
struct boot_pd boot_create_pd(const char *elf, seL4_CPtr fault_slot, seL4_Word priority);
/* Put a copy of a root task capability into a slot of the domain's CSpace. */
void boot_give_cap(const struct boot_pd *pd, seL4_Word slot, seL4_CPtr cap,
                   seL4_CapRights_t rights, seL4_Word badge);
/* Map a page of a domain's fixed data region (AGENTIC_PD_*_ADDR). */
void boot_map_static(const struct boot_pd *pd, seL4_CPtr frame, seL4_Word address);
void boot_start_pd(const struct boot_pd *pd, seL4_Word argument);

/* Allocate a zeroed page that the root task has mapped as well. */
seL4_CPtr boot_alloc_buffer(volatile seL4_Word **window);

/* ---- monitor.c: the capability monitor ---------------------------------- */

void monitor_init(void);
void monitor_add_pd(agentic_pd_id_t id, const struct boot_pd *pd);
/* `frame` must be the original capability to the buffer, and `window` the
 * monitor's own mapping of it. `clearance` must admit `label`. */
void monitor_add_object(agentic_object_id_t id, seL4_CPtr frame, volatile seL4_Word *window,
                        agentic_label_t label, agentic_label_t clearance);
/* Serve requests on the control endpoint. Does not return. */
void monitor_serve(seL4_CPtr endpoint) __attribute__((noreturn));

#endif /* AGENTIC_SYSTEM_H */

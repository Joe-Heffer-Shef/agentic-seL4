/*
 * Root task of the benchmark images: builds the system that bench.h describes, then
 * becomes the monitor. The monitor, the loader and the tool runtime are those of the
 * sandbox image.
 */

#include <utils/util.h>
#include <sel4utils/sel4_zf_logif.h>

#include <agentic/loader.h>
#include <agentic/platform.h>

#include "bench.h"

/* Endpoint capabilities live at once: the client's, and those of the others. */
#ifdef BENCH_HIGH_LIMITS
#define GRANTS 1001
#else
#define GRANTS 1
#endif

static struct agentic_monitor monitor;

/* serve.c is compiled to call this in place of agentic_dispatch, which adds one
 * comparison to each request. */
struct agentic_reply bench_dispatch(struct agentic_monitor *m, uint64_t op, const uint64_t *args,
                                    uint32_t count);

static struct agentic_reply forget(struct agentic_monitor *m, const uint64_t *args)
{
    struct agentic_reply refused = {AGENTIC_BAD_REQUEST, 0}, done = {AGENTIC_OK, 0};

    if (args[0] >= m->pd_count || args[1] >= m->object_count || args[2] > AGENTIC_MAX_BADGE) {
        return refused;
    }
    struct agentic_pd *p = &m->pds[args[0]];
    for (uint32_t s = 1; s <= p->slots; s++) {
        if (p->caps[s].live) {
            return refused;
        }
    }
    p->slots = 0;
    m->objects[args[1]].badge_used[args[2]] = false;
    return done;
}

struct agentic_reply bench_dispatch(struct agentic_monitor *m, uint64_t op, const uint64_t *args,
                                    uint32_t count)
{
    return op == BENCH_FORGET ? forget(m, args) : agentic_dispatch(m, op, args, count);
}

static void describe_system(void)
{
    bool ok = true;

    agentic_init(&monitor);
    for (int pd = 0; pd < BENCH_PD_COUNT; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, BENCH_PD_TOOL);
    ok = ok
         && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, BENCH_PD_TOOL);
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");
}

static void load_client(agentic_pd_id_t pd, seL4_CPtr reports)
{
    seL4_CPtr commands = agentic_load_endpoint();

    agentic_load_domain(pd, "client", "client", PRIORITY_AGENT, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    agentic_load_give(pd, SLOT_REPORTS, reports, seL4_CanWrite, BADGE_REPORT(pd));
    agentic_load_give(pd, SLOT_COMMANDS, commands, seL4_CanRead, 0);
    agentic_load_give(BENCH_PD_DRIVER, SLOT_COMMANDS_TO(pd), commands, seL4_CanWrite, 0);
    agentic_load_accept_grants(pd);
}

int main(void)
{
    const seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);

    agentic_load_init();
    seL4_CPtr port = agentic_load_uart();
    uart_init(agentic_load_view_uart(port), false);
    describe_system();

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();
    agentic_load_domain(BENCH_PD_DRIVER, "driver", "driver", PRIORITY_SUPERVISOR, seL4_CapNull, 0);
    agentic_load_give(BENCH_PD_DRIVER, SLOT_CONTROL, control, call, 1);
    agentic_load_give(BENCH_PD_DRIVER, SLOT_REPORTS, reports, seL4_CanRead, 0);
    agentic_load_give_uart(BENCH_PD_DRIVER, BENCH_SLOT_UART, port);
    for (agentic_pd_id_t pd = BENCH_PD_CLIENT; pd < BENCH_PD_TOOL; pd++) {
        load_client(pd, reports);
    }
    agentic_load_grant_slots(GRANTS);
    seL4_CPtr tool = agentic_load_tool_server(BENCH_PD_TOOL, BENCH_TOOL, "tool", "tool", reports);
    agentic_load_give(BENCH_PD_DRIVER, BENCH_SLOT_TOOL, tool, call, BENCH_BADGE_DRIVER);
    agentic_load_tool_buffer(&monitor, BENCH_BUFFER, BENCH_PD_TOOL, BIT(BENCH_PD_CLIENT),
                             BUFFER_VADDR);

    for (agentic_pd_id_t pd = BENCH_PD_COUNT; pd > 0; pd--) {
        agentic_load_start(pd - 1, pd - 1 == BENCH_PD_TOOL);
    }
    agentic_serve(&monitor, agentic_load_finish(control));
    return 0;
}

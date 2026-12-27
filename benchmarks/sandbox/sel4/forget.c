/*
 * The one request that only the monitor of the benchmark images answers (bench.h). The rest of
 * the monitor and the tool runtime are those of the sandbox image.
 */

#include <agentic/core.h>

#include "bench.h"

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

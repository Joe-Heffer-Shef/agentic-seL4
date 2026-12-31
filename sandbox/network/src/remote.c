/*
 * The part that the networked tools share: pass a request over the link and hold the
 * call until the answer comes, or until the time is up. The server itself never waits for the network, so it
 * can always do what the monitor asks.
 *
 * One request is outstanding at a time, for all clients together. A second client is
 * told that the server is busy, so clients that must not learn about each other need
 * separate servers.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

static uint32_t number;  /* of the last request, never reused */
static uint64_t waiting; /* the client whose call is held, or 0 */
static uint64_t ticks;   /* since that call */
static uint8_t staging[AGENTIC_LINK_DATA]; /* private, between a client and the link */

/* An entry that ends after the site's name, as https://site.example/ does, has three slashes.
 * One with a path is not the start of anything, because /a/../b would get round it. */
static bool is_site(const char *entry, uint64_t length)
{
    uint64_t slashes = 0;

    for (uint64_t i = 0; i < length; i++) {
        slashes += entry[i] == '/';
    }
    return slashes == 3 && entry[length - 1] == '/';
}

static bool entry_allows(const char *entry, uint64_t length, const volatile uint8_t *address,
                         uint64_t address_length)
{
    if (length == 1 && entry[0] == '*') {
        return true;
    }
    if (length == 0 || length > address_length
        || (length < address_length && !is_site(entry, length))) {
        return false;
    }
    for (uint64_t i = 0; i < length; i++) {
        if (address[i] != (uint8_t)entry[i]) {
            return false;
        }
    }
    return true;
}

bool agentic_remote_may_reach(const volatile uint8_t *address, uint64_t length)
{
    const char *list = agentic_tool_link().allowed;
    uint64_t start = 0;

    if (list == NULL) {
        return true;
    }
    for (uint64_t at = 0; at < AGENTIC_TOOL_BUF_SIZE; at++) {
        if (list[at] != '\n' && list[at] != '\0') {
            continue;
        }
        if (entry_allows(list + start, at - start, address, length)) {
            return true;
        }
        if (list[at] == '\0') {
            return false;
        }
        start = at + 1;
    }
    return false;
}

void agentic_remote_start(uint64_t badge, uint64_t length, agentic_remote_accept_t accept,
                          struct agentic_tool_reply *reply)
{
    struct agentic_tool_link link = agentic_tool_link();
    bool accepted;

    if (link.request == NULL || waiting != 0) {
        reply->status = AGENTIC_TOOL_FAILED;
        return;
    }
    reply->status = AGENTIC_TOOL_REFUSED;
    if (length == 0 || length > AGENTIC_LINK_DATA || !agentic_tool_take(badge, staging, length)) {
        return;
    }
    AGENTIC_TOOL_CALLS(accept) accepted = accept == NULL || accept(staging, length);
    if (!accepted) {
        return;
    }
    link.request->number = 0;
    for (uint64_t i = 0; i < length; i++) {
        link.request->data[i] = staging[i];
    }
    link.request->length = (uint32_t)length;
    number++;
    if (number == 0) {
        number = 1;
    }
    link.request->number = number;
    waiting = badge;
    ticks = 0;
    AGENTIC_TOOL_CALLS(notify) link.notify();
    reply->status = AGENTIC_TOOL_HELD;
}

/* The network domain is not trusted to give a length that fits. */
void agentic_remote_wake(void)
{
    struct agentic_tool_link link = agentic_tool_link();
    struct agentic_tool_reply reply = {AGENTIC_TOOL_FAILED, 0, 0, 0};
    uint64_t badge = waiting;
    uint32_t length;

    if (waiting == 0 || link.answer == NULL || link.answer->number != number) {
        return; /* nothing yet, or the answer to a call that was aborted */
    }
    length = link.answer->length;
    for (uint32_t i = 0; i < length && i < AGENTIC_LINK_DATA; i++) {
        staging[i] = link.answer->data[i];
    }
    if (link.answer->status == AGENTIC_TOOL_OK && length <= AGENTIC_LINK_DATA
        && agentic_tool_put(badge, staging, length, length)) {
        reply.status = AGENTIC_TOOL_OK;
        reply.length = length;
    } else if (link.answer->status == AGENTIC_TOOL_NO_ANSWER) {
        reply.status = AGENTIC_TOOL_NO_ANSWER; /* it may have been carried out */
    }
    waiting = 0;
    agentic_tool_answer(badge, reply);
}

/* The first tick can come at once, so the limit is over when one more has come. The request
 * is withdrawn, and a late answer is ignored like that to an aborted call. */
void agentic_remote_tick(void)
{
    struct agentic_tool_link link = agentic_tool_link();
    struct agentic_tool_reply reply = {AGENTIC_TOOL_NO_ANSWER, 0, 0, 0};
    uint64_t badge = waiting;

    if (waiting == 0 || link.seconds == 0) {
        return;
    }
    ticks++;
    if (ticks <= link.seconds) {
        return;
    }
    link.request->number = 0;
    waiting = 0;
    agentic_tool_answer(badge, reply);
}

/* A request is started as soon as it is received. */
bool agentic_remote_drain(uint64_t badge)
{
    (void)badge;
    return true;
}

bool agentic_remote_abort(uint64_t badge)
{
    if (waiting == badge) {
        agentic_tool_link().request->number = 0;
        waiting = 0;
    }
    return true;
}

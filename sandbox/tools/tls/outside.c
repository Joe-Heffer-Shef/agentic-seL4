/* See outside.h. */

#include <stddef.h>

#include "outside.h"
#include "tls.h"

static struct agentic_link_page request_page; /* written by remote.c */
static struct agentic_link_page answer_page;  /* read by remote.c */

static struct agentic_stream_page *to_network;
static const struct agentic_stream_page *from_network;
static void (*wake_network)(void);

static const struct outside_protocol *tool; /* NULL until set_up has run */
static bool usable;                         /* and has worked */

static uint32_t connections; /* how many there have been */
static uint32_t active;      /* the number of the request that has one, or 0 */
static struct outside_call call;

static uint32_t put_bytes(const uint8_t *from, uint32_t length)
{
    return agentic_stream_put(to_network, from_network, from, length);
}

static uint32_t take_bytes(uint8_t *to, uint32_t room)
{
    uint32_t count = agentic_stream_peek(to_network, from_network, to, room);

    agentic_stream_taken(to_network, count);
    return count;
}

static bool line_closed(void)
{
    return from_network->connection == to_network->connection && from_network->closed != 0;
}

static const struct tls_line line = {put_bytes, take_bytes, line_closed};

/* End the connection, and leave nothing of the request in this memory. */
static void hang_up(void)
{
    active = 0;
    tls_close();
    agentic_stream_begin(to_network, 0);
    tool->wipe();
    agentic_tool_wipe((uint8_t *)&call, sizeof call);
    wake_network();
}

/* Give remote.c the answer to its request. It looks at the next signal. */
static void finish(bool ok)
{
    answer_page.number = 0;
    if (ok) {
        answer_page.status = AGENTIC_TOOL_OK;
    } else {
        answer_page.status = call.unsure ? AGENTIC_TOOL_NO_ANSWER : AGENTIC_TOOL_FAILED;
    }
    answer_page.length = ok ? call.answer_length : 0;
    for (uint32_t i = 0; i < answer_page.length; i++) {
        answer_page.data[i] = call.answer[i];
    }
    answer_page.number = active;
    hang_up();
}

static enum tls_result send_some(void)
{
    uint32_t count;
    enum tls_result result = tls_write(call.send, call.send_length, &count);

    call.send += count;
    call.send_length -= count;
    return result;
}

/* Read some of the answer, and finish if it is complete or wrong. */
static enum tls_result receive_some(void)
{
    static uint8_t bytes[512];
    uint32_t count;
    enum tls_result result = tls_read(bytes, sizeof bytes, &count);

    for (uint32_t i = 0; i < count; i++) {
        /* The other side has answered what it has not been sent yet. */
        enum outside_state state =
            call.send_length > 0 ? OUTSIDE_FAILED : tool->take(&call, bytes[i]);
        if (state != OUTSIDE_MORE) {
            finish(state == OUTSIDE_DONE);
            break;
        }
    }
    return result;
}

/* Do everything that needs no more bytes from the other side. */
static void carry_on(void)
{
    if (active == 0) {
        return;
    }
    const uint32_t put = to_network->put;
    const uint32_t taken = to_network->taken;
    enum tls_result result = TLS_OK;

    while (active != 0 && result == TLS_OK) {
        result = call.send_length > 0 ? send_some() : receive_some();
    }
    if (active == 0) {
        return;
    }
    if (result == TLS_FAILED) {
        finish(false);
    } else if (to_network->put != put || to_network->taken != taken) {
        wake_network();
    }
}

/* In place of the network domain's wake: remote.c has written a request. */
static void take_request(void)
{
    static uint8_t copy[AGENTIC_LINK_DATA];
    const uint32_t length = request_page.length;

    active = request_page.number;
    for (uint32_t i = 0; i < length && i < sizeof copy; i++) {
        copy[i] = request_page.data[i];
    }
    const bool begun = usable && tool->begin(&call, copy, length);
    agentic_tool_wipe(copy, sizeof copy);
    if (!begun || !tls_open(call.host)) {
        finish(false);
        return;
    }
    if (++connections == 0) {
        connections = 1;
    }
    agentic_stream_call(to_network, connections, call.host, call.port);
    carry_on();
}

/* At the first request, take the place of the network domain. */
static void set_up(const struct outside_protocol *protocol)
{
    struct agentic_tool_link link = agentic_tool_link();
    const struct agentic_private_pages *pages = agentic_tool_private();

    tool = protocol;
    if (link.request == NULL) {
        return; /* remote.c refuses everything */
    }
    to_network = (struct agentic_stream_page *)link.request;
    from_network = (const struct agentic_stream_page *)link.answer;
    wake_network = link.notify;
    /* Also if this fails, or remote.c would show the requests to the network domain. */
    link.request = &request_page;
    link.answer = &answer_page;
    link.notify = take_request;
    agentic_tool_set_link(link);
    usable = pages != NULL && tool->valid(pages) && tls_start(&pages->trust, &pages->seed, &line);
}

/* remote.c has given up on the request: its client has gone, or the time is up. */
static void hang_up_if_withdrawn(void)
{
    if (active != 0 && request_page.number != active) {
        hang_up();
    }
}

void outside_handle(const struct outside_protocol *protocol, agentic_remote_accept_t accept,
                    uint64_t badge, uint64_t length, struct agentic_tool_reply *reply)
{
    if (tool == NULL) {
        set_up(protocol);
    }
    agentic_remote_start(badge, length, accept, reply);
}

bool outside_abort(uint64_t badge)
{
    bool ok = agentic_remote_abort(badge);

    hang_up_if_withdrawn();
    return ok;
}

void outside_wake(void)
{
    carry_on();
    agentic_remote_wake();
}

/* An answer that take_request gave at once waits for this. */
void outside_tick(void)
{
    tls_second();
    agentic_remote_wake();
    agentic_remote_tick();
    hang_up_if_withdrawn();
}

/*
 * web-fetch in the agent image: HTTP GET requests over TLS (../tls/outside.h). tool.c describes
 * the tool.
 *
 * A redirect is not followed, because the policy may not allow where it leads. The client gets the
 * status of any answer other than 200 as text. A page that is too long is cut.
 */

#include <stddef.h>

#include "../tls/http.h"
#include "../tls/outside.h"
#include "../tls/writer.h"
#include "address.h"

static uint8_t request[MAX_ADDRESS + AGENTIC_STREAM_HOST + 256u];
static struct http_answer answer;
static uint8_t page[AGENTIC_LINK_DATA];
static uint32_t page_length;

/* It has no settings but the authorities, which outside.c reads. */
static bool valid(const struct agentic_private_pages *pages)
{
    (void)pages;
    return true;
}

static bool take_body(uint8_t byte)
{
    if (page_length < sizeof page) {
        page[page_length++] = byte;
    }
    return true;
}

static bool begin(struct outside_call *call, const uint8_t *data, uint32_t length)
{
    struct address address;
    struct writer w = {request, sizeof request, 0, false};

    if (!address_read(&address, data, length)) {
        return false; /* it was accepted, so this cannot happen */
    }
    for (uint32_t i = 0; i < sizeof address.host; i++) {
        call->host[i] = address.host[i];
        if (address.host[i] == '\0') {
            break;
        }
    }
    call->port = address.port;
    put_text(&w, "GET ");
    if (address.path == address.end) {
        put_text(&w, "/");
    }
    for (uint32_t i = address.path; i < address.end; i++) {
        put(&w, data[i]);
    }
    put_text(&w, " HTTP/1.1\r\nHost: ");
    for (uint32_t i = sizeof "https://" - 1; i < address.path; i++) {
        put(&w, data[i]);
    }
    put_text(&w,
             "\r\nUser-Agent: agentic\r\nAccept-Encoding: identity\r\nConnection: close\r\n\r\n");
    call->send = request;
    call->send_length = w.length;
    http_start(&answer, take_body);
    page_length = 0;
    return !w.full;
}

static enum outside_state take(struct outside_call *call, uint8_t byte)
{
    struct writer w = {call->answer, sizeof call->answer, 0, false};
    enum http_state state = http_take(&answer, byte);

    if (state == HTTP_BAD || (state == HTTP_MORE && page_length < sizeof page)) {
        return state == HTTP_BAD ? OUTSIDE_FAILED : OUTSIDE_MORE;
    }
    if (state == HTTP_OTHER) {
        put_text(&w, "HTTP status ");
        put_number(&w, answer.status);
    } else {
        for (uint32_t i = 0; i < page_length; i++) {
            put(&w, page[i]);
        }
    }
    call->answer_length = w.length;
    return OUTSIDE_DONE;
}

static void wipe(void)
{
    agentic_tool_wipe(request, sizeof request);
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    static const struct outside_protocol protocol = {valid, begin, take, wipe};

    outside_handle(&protocol, address_accept, badge, arg, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "web-fetch",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = outside_abort,
    .wake = outside_wake,
    .tick = outside_tick,
};

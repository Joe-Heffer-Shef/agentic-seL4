/*
 * llm-inference in the agent image: model inference at a provider outside, over TLS. The API
 * key is here and in no other domain. tool.c is the plain version, for the scenarios.
 *
 * The shared part of the networked tools (sandbox/network/src/remote.c) holds the client's
 * call. It leaves a prompt in a page and waits for an answer in another. In web-fetch and email the
 * network domain is behind those pages. Here they are private, and this file is
 * behind them: it encrypts the request and passes only that to the network domain, as a stream
 * of bytes (agentic/stream.h).
 */

#include <stddef.h>

#include <agentic/link.h>
#include <agentic/provider.h>
#include <agentic/stream.h>
#include <agentic/tool.h>

#include "http.h"
#include "tls.h"

static struct agentic_link_page prompt_page; /* written by remote.c */
static struct agentic_link_page answer_page; /* read by remote.c */

static struct agentic_stream_page *to_network;
static const struct agentic_stream_page *from_network;
static void (*wake_network)(void);

static const struct agentic_provider *provider;
static bool started; /* set_up has run */
static bool usable;  /* and has worked */

static uint32_t connections; /* how many there have been */
static uint32_t active;      /* the number of the prompt that has one, or 0 */
static uint8_t request[HTTP_REQUEST_ROOM];
static uint32_t request_length;
static uint32_t request_sent;
static struct http_answer answer;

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

/* End the connection, and leave nothing of the prompt or the key in the request. */
static void hang_up(void)
{
    active = 0;
    tls_close();
    agentic_stream_begin(to_network, 0);
    agentic_tool_wipe(request, request_length);
    request_length = 0;
    wake_network();
}

/* Give remote.c the answer to its prompt. It looks at the next signal. */
static void finish(bool ok)
{
    answer_page.number = 0;
    answer_page.status = ok ? AGENTIC_TOOL_OK : AGENTIC_TOOL_FAILED;
    answer_page.length = ok ? answer.json.length : 0;
    for (uint32_t i = 0; i < answer_page.length; i++) {
        answer_page.data[i] = answer.json.text[i];
    }
    answer_page.number = active;
    hang_up();
}

static enum tls_result send_request(void)
{
    uint32_t count;
    enum tls_result result =
        tls_write(request + request_sent, request_length - request_sent, &count);

    request_sent += count;
    return result;
}

/* Read some of the answer, and finish if it is complete or wrong. */
static enum tls_result receive_answer(void)
{
    static uint8_t bytes[512];
    uint32_t count;
    enum tls_result result = tls_read(bytes, sizeof bytes, &count);

    for (uint32_t i = 0; i < count; i++) {
        enum http_state state = http_take(&answer, bytes[i]);
        if (state != HTTP_MORE) {
            finish(state == HTTP_DONE);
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
        result = request_sent < request_length ? send_request() : receive_answer();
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

/* In place of the network domain's wake: remote.c has written a prompt. */
static void take_prompt(void)
{
    static uint8_t prompt[AGENTIC_LINK_DATA];
    const uint32_t length = prompt_page.length;

    active = prompt_page.number;
    request_sent = 0;
    for (uint32_t i = 0; i < length && i < sizeof prompt; i++) {
        prompt[i] = prompt_page.data[i];
    }
    request_length = usable ? http_request(request, sizeof request, provider, prompt, length) : 0;
    agentic_tool_wipe(prompt, sizeof prompt);
    if (request_length == 0 || !tls_open()) {
        finish(false);
        return;
    }
    http_start(&answer);
    if (++connections == 0) {
        connections = 1;
    }
    agentic_stream_begin(to_network, connections);
    carry_on();
}

/* At the first request, take the place of the network domain. */
static void set_up(void)
{
    struct agentic_tool_link link = agentic_tool_link();
    const struct agentic_provider_pages *pages = agentic_tool_private();

    started = true;
    if (link.request == NULL) {
        return; /* remote.c refuses everything */
    }
    to_network = (struct agentic_stream_page *)link.request;
    from_network = (const struct agentic_stream_page *)link.answer;
    wake_network = link.notify;
    /* Also if this fails, or remote.c would show the prompts to the network domain. */
    link.request = &prompt_page;
    link.answer = &answer_page;
    link.notify = take_prompt;
    agentic_tool_set_link(link);
    if (pages != NULL) {
        provider = &pages->provider;
        usable = http_settings_valid(provider) && tls_start(provider, &pages->seed, &line);
    }
}

/* remote.c has given up on the prompt: its client has gone, or the time is up. */
static void hang_up_if_withdrawn(void)
{
    if (active != 0 && prompt_page.number != active) {
        hang_up();
    }
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    if (!started) {
        set_up();
    }
    agentic_remote_start(badge, arg, NULL, reply);
}

static bool abort_call(uint64_t badge)
{
    bool ok = agentic_remote_abort(badge);

    hang_up_if_withdrawn();
    return ok;
}

static void wake(void)
{
    carry_on();
    agentic_remote_wake();
}

/* An answer that take_prompt gave at once waits for this. */
static void tick(void)
{
    tls_second();
    agentic_remote_wake();
    agentic_remote_tick();
    hang_up_if_withdrawn();
}

const struct agentic_tool agentic_this_tool = {
    .name = "llm-inference",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = abort_call,
    .wake = wake,
    .tick = tick,
};

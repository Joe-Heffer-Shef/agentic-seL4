/*
 * llm-inference in the agent image: model inference at a provider outside, over TLS. The API
 * key is here and in no other domain. tool.c is the plain version, for the scenarios.
 */

#include <stddef.h>

#include "../tls/http.h"
#include "../tls/outside.h"
#include "json.h"
#include "request.h"

#define HTTPS 443u

_Static_assert(sizeof((struct agentic_provider *)0)->host <= AGENTIC_STREAM_HOST, "a name fits");

static const struct agentic_provider *provider;
static uint8_t request[REQUEST_ROOM];
static struct http_answer answer;
static struct json_answer json;

static bool valid(const struct agentic_private_pages *pages)
{
    provider = &pages->provider;
    return request_settings_valid(provider);
}

static bool take_body(uint8_t byte)
{
    return json_take(&json, byte);
}

static bool begin(struct outside_call *call, const uint8_t *prompt, uint32_t length)
{
    for (uint32_t i = 0; i < sizeof provider->host; i++) {
        call->host[i] = provider->host[i];
    }
    call->port = HTTPS;
    call->send = request;
    call->send_length = request_write(request, sizeof request, provider, prompt, length);
    http_start(&answer, take_body);
    json_start(&json);
    return call->send_length > 0;
}

static enum outside_state take(struct outside_call *call, uint8_t byte)
{
    enum http_state state = http_take(&answer, byte);

    if (state == HTTP_MORE) {
        return OUTSIDE_MORE;
    }
    if (state != HTTP_DONE || !json_done(&json)) {
        return OUTSIDE_FAILED;
    }
    for (uint32_t i = 0; i < json.length; i++) {
        call->answer[i] = json.text[i];
    }
    call->answer_length = json.length;
    return OUTSIDE_DONE;
}

static void wipe(void)
{
    agentic_tool_wipe(request, sizeof request);
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    static const struct outside_protocol protocol = {valid, begin, take, wipe};

    outside_handle(&protocol, NULL, badge, arg, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "llm-inference",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = outside_abort,
    .wake = outside_wake,
    .tick = outside_tick,
};

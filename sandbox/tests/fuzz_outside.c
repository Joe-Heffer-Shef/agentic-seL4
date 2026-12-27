/*
 * Random answers of a provider, random link pages of a compromised network domain, and random
 * addresses and messages of a client, to the code of the networked tools that reads them, for a
 * build with the compiler's sanitisers. test_outside.py compiles and runs it.
 *
 * Arguments: a seed and the number of rounds. Prints how many answers were accepted.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <agentic/stream.h>

#include "../tools/email/message.h"
#include "../tools/llm-inference/json.h"
#include "../tools/llm-inference/request.h"
#include "../tools/tls/http.h"
#include "../tools/web-fetch/address.h"

static uint64_t state;

static const char *const pieces[] = {
    "HTTP/1.1 200 OK\r\n",
    "HTTP/1.1 100 Continue\r\n\r\n",
    "Content-Length: 40\r\n",
    "Transfer-Encoding: chunked\r\n",
    "\r\n",
    "1f\r\n",
    "0\r\n",
    "ffffffff\r\n",
    "{",
    "}",
    "[",
    "]",
    "\"choices\":",
    "\"message\":",
    "\"content\":",
    "\"",
    "\\u",
    "d83d",
    "de00",
    "\\",
    "text",
    ",",
    ":",
    "null",
    "-1.5e3",
    " ",
    "\xf0\x9f",
    "[[[[[[[[[[[[[[[[",
};
#define COUNT(array) (sizeof(array) / sizeof(array)[0])

/* Then the rounds often get as far as the answer. */
static const char start[] = "HTTP/1.1 200 OK\r\nContent-Length: 47\r\n\r\n"
                            "{\"choices\":[{\"message\":{\"content\":\"";

static uint64_t draw(uint64_t limit)
{
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state % limit;
}

static enum http_state give(struct http_answer *answer, const char *text)
{
    enum http_state result = HTTP_MORE;

    for (size_t i = 0; text[i] != '\0' && result == HTTP_MORE; i++) {
        /* One byte in 200 is wrong. */
        result = http_take(answer, (uint8_t)(draw(200) == 0 ? draw(256) : (uint8_t)text[i]));
    }
    return result;
}

static struct json_answer json;

static bool take_body(uint8_t byte)
{
    return json_take(&json, byte);
}

static bool answer_round(void)
{
    static struct http_answer parser;
    struct http_answer *answer = &parser;
    enum http_state result;

    json_start(&json);
    http_start(answer, take_body);
    result = draw(4) == 0 ? HTTP_MORE : give(answer, start);
    if (result == HTTP_MORE && draw(3) == 0) {
        result = give(answer, "hello\"}}]}  ");
    }
    for (int i = 0; i < 200 && result == HTTP_MORE; i++) {
        result = give(answer, pieces[draw(COUNT(pieces))]);
    }
    if (json.length > sizeof json.text) {
        abort();
    }
    return result == HTTP_DONE && json_done(&json);
}

/* The sanitiser sees a step outside either page. */
static void stream_round(void)
{
    static struct agentic_stream_page mine_page, their_page;
    struct agentic_stream_page *mine = &mine_page, *theirs = &their_page;
    uint8_t bytes[300];

    memset(bytes, 1, sizeof bytes);
    agentic_stream_begin(mine, 1);
    for (int i = 0; i < 50; i++) {
        theirs->connection = (uint32_t)draw(3);
        theirs->put = (uint32_t)(draw(2) == 0 ? draw(4096) : draw(1ull << 32));
        theirs->taken = (uint32_t)(draw(2) == 0 ? draw(4096) : draw(1ull << 32));
        (void)agentic_stream_put(mine, theirs, bytes, (uint32_t)draw(sizeof bytes + 1));
        agentic_stream_taken(
            mine, agentic_stream_peek(mine, theirs, bytes, (uint32_t)draw(sizeof bytes + 1)));
    }
}

static void request_round(void)
{
    static const struct agentic_provider provider = {
        .host = "h", .path = "/", .model = "m", .key = "k"};
    const uint32_t length = (uint32_t)draw(AGENTIC_LINK_DATA + 1);
    static uint8_t room[AGENTIC_LINK_DATA], to[REQUEST_ROOM];
    uint8_t *prompt = room + sizeof room - length; /* the sanitiser sees a read past its end */

    for (uint32_t i = 0; i < length; i++) {
        prompt[i] = (uint8_t)draw(256);
    }
    if (request_write(to, sizeof to, &provider, prompt, length) == 0) {
        abort(); /* the longest prompt fits */
    }
    /* With less room than that. */
    (void)request_write(to + sizeof to - 5000, 5000, &provider, prompt, length);
}

/* Every part that is found lies inside the text, and the sanitiser sees a read past its end. */
static void client_round(void)
{
    static const char *const starts[] = {"https://a.b:443/x#", "https://",
                                         "To: a@b\nSubject: c\n\nd", "To: a@b\n\n"};
    const char *begin = starts[draw(COUNT(starts))];
    const size_t known = strlen(begin), length = known + (size_t)draw(300);
    static uint8_t room[1024];
    uint8_t *text = room + sizeof room - length;
    struct address address;
    struct message message;

    for (size_t i = 0; i < length; i++) {
        text[i] = (uint8_t)(i < known && draw(50) != 0 ? (uint8_t)begin[i] : ' ' + draw(100));
    }
    if (address_read(&address, text, length)
        && (address.path > address.end || address.end > length || address.port > 65535)) {
        abort();
    }
    if (message_read(&message, text, length)
        && (message.to.start + message.to.length > length || message.to.length > MAX_RECIPIENT
            || message.subject.start + message.subject.length > length
            || message.body.start + message.body.length != length)) {
        abort();
    }
}

/* The parsers need only its name. */
bool agentic_remote_may_reach(const volatile uint8_t *address, uint64_t length)
{
    (void)address;
    (void)length;
    return true;
}

int main(int argc, char **argv)
{
    unsigned long accepted = 0;

    if (argc != 3) {
        return 2;
    }
    state = strtoull(argv[1], NULL, 10) + 1;
    for (unsigned long rounds = strtoul(argv[2], NULL, 10); rounds > 0; rounds--) {
        accepted += answer_round();
        stream_round();
        client_round();
        if (rounds % 16 == 0) {
            request_round();
        }
    }
    printf("%lu\n", accepted);
    return 0;
}

/*
 * Random answers of a provider, and random link pages of a compromised network domain, to
 * the code of llm-inference that reads them, for a build with the compiler's sanitisers.
 * test_provider.py compiles and runs it.
 *
 * Arguments: a seed and the number of rounds. Prints how many answers were accepted.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <agentic/stream.h>

#include "../tools/llm-inference/http.h"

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

static bool answer_round(void)
{
    static struct http_answer parser;
    struct http_answer *answer = &parser;
    enum http_state result;

    http_start(answer);
    result = draw(4) == 0 ? HTTP_MORE : give(answer, start);
    if (result == HTTP_MORE && draw(3) == 0) {
        result = give(answer, "hello\"}}]}  ");
    }
    for (int i = 0; i < 200 && result == HTTP_MORE; i++) {
        result = give(answer, pieces[draw(COUNT(pieces))]);
    }
    if (answer->json.length > sizeof answer->json.text) {
        abort();
    }
    return result == HTTP_DONE;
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
        .host = "h", .path = "/", .model = "m", .key = "k", .root_length = 1};
    const uint32_t length = (uint32_t)draw(AGENTIC_LINK_DATA + 1);
    static uint8_t room[AGENTIC_LINK_DATA], to[HTTP_REQUEST_ROOM];
    uint8_t *prompt = room + sizeof room - length; /* the sanitiser sees a read past its end */

    for (uint32_t i = 0; i < length; i++) {
        prompt[i] = (uint8_t)draw(256);
    }
    if (http_request(to, sizeof to, &provider, prompt, length) == 0) {
        abort(); /* the longest prompt fits */
    }
    /* With less room than that. */
    (void)http_request(to + sizeof to - 5000, 5000, &provider, prompt, length);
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
        if (rounds % 16 == 0) {
            request_round();
        }
    }
    printf("%lu\n", accepted);
    return 0;
}

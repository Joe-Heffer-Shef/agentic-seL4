/*
 * The request to the model's provider, and its answer: HTTP/1.1 with one request on each
 * connection. No kernel calls and no TLS, so that host tests can cover it.
 */

#ifndef HTTP_H
#define HTTP_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/link.h>
#include <agentic/provider.h>

#include "json.h"

/* A prompt byte takes at most six bytes. The rest is for the headers and the settings. */
#define HTTP_REQUEST_ROOM (6u * AGENTIC_LINK_DATA + 1280u)

/* Are the settings complete and safe to put in a request? */
bool http_settings_valid(const struct agentic_provider *provider);

/* Write the request. Returns its length, or 0 if it does not fit. */
uint32_t http_request(uint8_t *to, uint32_t room, const struct agentic_provider *provider,
                      const uint8_t *prompt, uint32_t length);

enum http_state { HTTP_MORE, HTTP_DONE, HTTP_BAD };

#define HTTP_LINE 64u
struct http_answer {
    struct json_answer json; /* what the model wrote */
    /* The rest is for http.c. */
    uint8_t part;
    char line[HTTP_LINE]; /* the start of the current line, without letter case */
    uint32_t line_length;
    uint32_t status;
    bool chunked;
    bool has_length;
    uint32_t left; /* of the body or the chunk */
};

void http_start(struct http_answer *answer);
/* HTTP_DONE when the answer is complete and has what the model wrote. HTTP_BAD for anything
 * else that ends it, such as an error of the provider. */
enum http_state http_take(struct http_answer *answer, uint8_t byte);

#endif /* HTTP_H */

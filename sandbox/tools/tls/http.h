/*
 * Reads the answer to an HTTP/1.1 request, with one request on each connection. No kernel calls and
 * no TLS, so that host tests can cover it.
 */

#ifndef HTTP_H
#define HTTP_H

#include <stdbool.h>
#include <stdint.h>

enum http_state {
    HTTP_MORE,
    HTTP_DONE,  /* status 200, and all of the body has come */
    HTTP_OTHER, /* another status, and nothing after the headers is read */
    HTTP_BAD,
};

#define HTTP_LINE 64u
struct http_answer {
    uint32_t status;
    /* The rest is for http.c. */
    bool (*take_body)(uint8_t byte);
    uint8_t part;
    char line[HTTP_LINE]; /* the start of the current line, without letter case */
    uint32_t line_length;
    bool chunked;
    bool has_length;
    uint32_t left; /* of the body or the chunk */
};

/* `take_body` gets each byte of the body, and returns false if it is not what it should be. */
void http_start(struct http_answer *answer, bool (*take_body)(uint8_t byte));
enum http_state http_take(struct http_answer *answer, uint8_t byte);

#endif /* HTTP_H */

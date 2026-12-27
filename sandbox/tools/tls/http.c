/* See http.h. */

#include <stddef.h>

#include "http.h"

/* Where the next byte of the answer belongs. */
enum {
    STATUS_LINE,
    HEADER,
    BODY,
    CHUNK_SIZE,
    CHUNK,
    CHUNK_END, /* the empty line after a chunk */
    TRAILER    /* after the last chunk */
};

void http_start(struct http_answer *a, bool (*take_body)(uint8_t byte))
{
    a->take_body = take_body;
    a->part = STATUS_LINE;
    a->line_length = 0;
    a->status = 0;
    a->chunked = false;
    a->has_length = false;
    a->left = 0;
}

/* What follows `prefix` at the start of the line, or NULL if the line does not begin with it. */
static const char *after(const struct http_answer *a, const char *prefix)
{
    uint32_t i = 0;

    for (; prefix[i] != '\0'; i++) {
        if (a->line[i] != prefix[i]) {
            return NULL;
        }
    }
    while (a->line[i] == ' ' || a->line[i] == '\t') {
        i++;
    }
    return a->line + i;
}

/* Read a number that takes up the rest of the line, or for hexadecimal ones the part before
 * a semicolon. False if it is not one or is too large. */
static bool number(const char *text, uint32_t base, uint32_t *result)
{
    uint32_t value = 0;
    uint32_t i = 0;

    for (;; i++) {
        uint32_t digit;
        if (text[i] >= '0' && text[i] <= '9') {
            digit = (uint32_t)(text[i] - '0');
        } else if (base == 16 && text[i] >= 'a' && text[i] <= 'f') {
            digit = (uint32_t)(text[i] - 'a') + 10;
        } else {
            break;
        }
        if (value > (UINT32_MAX - digit) / base) {
            return false;
        }
        value = value * base + digit;
    }
    while (text[i] == ' ' || text[i] == '\t') {
        i++;
    }
    *result = value;
    return i > 0 && (text[i] == '\0' || (base == 16 && text[i] == ';'));
}

static enum http_state status_line(struct http_answer *a)
{
    const char *rest = after(a, "http/1.1 ");

    for (uint32_t i = 0; rest != NULL && i < 3; i++) {
        if (rest[i] < '0' || rest[i] > '9') {
            return HTTP_BAD;
        }
        a->status = a->status * 10 + (uint32_t)(rest[i] - '0');
    }
    a->part = HEADER;
    return rest != NULL ? HTTP_MORE : HTTP_BAD;
}

static enum http_state end_headers(struct http_answer *a)
{
    if (a->status >= 100 && a->status < 200) {
        http_start(a, a->take_body); /* the real answer follows */
        return HTTP_MORE;
    }
    if (a->status != 200) {
        return HTTP_OTHER;
    }
    /* Without either, only the end of the connection would show whether all of it came. With
     * both, nobody can say which is right. */
    if (a->chunked == a->has_length) {
        return HTTP_BAD;
    }
    a->part = a->chunked ? CHUNK_SIZE : BODY;
    return !a->chunked && a->left == 0 ? HTTP_DONE : HTTP_MORE;
}

static bool is_chunked(const char *encoding)
{
    static const char name[] = "chunked";

    for (uint32_t i = 0; i < sizeof name; i++) {
        if (encoding[i] != name[i]) {
            return false;
        }
    }
    return true;
}

static enum http_state header(struct http_answer *a)
{
    if (a->line_length == 0) {
        return end_headers(a);
    }
    const char *length = after(a, "content-length:");
    const char *encoding = after(a, "transfer-encoding:");

    if (length != NULL) {
        if (a->has_length || !number(length, 10, &a->left)) {
            return HTTP_BAD;
        }
        a->has_length = true;
    }
    if (encoding != NULL) {
        if (a->chunked || !is_chunked(encoding)) {
            return HTTP_BAD;
        }
        a->chunked = true;
    }
    return HTTP_MORE;
}

static enum http_state chunk_size(struct http_answer *a)
{
    if (!number(a->line, 16, &a->left)) {
        return HTTP_BAD;
    }
    a->part = a->left == 0 ? TRAILER : CHUNK;
    return HTTP_MORE;
}

static enum http_state take_line(struct http_answer *a)
{
    switch (a->part) {
    case STATUS_LINE:
        return status_line(a);
    case HEADER:
        return header(a);
    case CHUNK_SIZE:
        return chunk_size(a);
    case CHUNK_END:
        a->part = CHUNK_SIZE;
        return a->line_length == 0 ? HTTP_MORE : HTTP_BAD;
    default:
        return a->line_length == 0 ? HTTP_DONE : HTTP_MORE;
    }
}

/* Collect the start of a line. No line that matters is longer. */
static enum http_state in_line(struct http_answer *a, uint8_t byte)
{
    if (byte != '\n') {
        if (byte != '\r' && a->line_length < HTTP_LINE - 1) {
            const bool capital = byte >= 'A' && byte <= 'Z';
            a->line[a->line_length++] = (char)(capital ? byte + ('a' - 'A') : byte);
        }
        return HTTP_MORE;
    }
    a->line[a->line_length] = '\0';
    enum http_state state = take_line(a);
    a->line_length = 0;
    return state;
}

enum http_state http_take(struct http_answer *a, uint8_t byte)
{
    if (a->part != BODY && a->part != CHUNK) {
        return in_line(a, byte);
    }
    if (!a->take_body(byte)) {
        return HTTP_BAD;
    }
    if (--a->left > 0) {
        return HTTP_MORE;
    }
    if (a->part == BODY) {
        return HTTP_DONE;
    }
    a->part = CHUNK_END;
    return HTTP_MORE;
}

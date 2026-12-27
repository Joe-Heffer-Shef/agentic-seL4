/* See http.h. */

#include <stddef.h>

#include "http.h"

/* The most that the model may write, in tokens. The agent can use at most 4064 bytes of it, but
 * some models think first, and that counts too. */
#define MAX_TOKENS "8000"

struct writer {
    uint8_t *to; /* NULL to count only */
    uint32_t room;
    uint32_t length;
    bool full;
};

static void put(struct writer *w, uint8_t byte)
{
    if (w->to != NULL) {
        if (w->length == w->room) {
            w->full = true;
            return;
        }
        w->to[w->length] = byte;
    }
    w->length++;
}

static void put_text(struct writer *w, const char *text)
{
    for (uint32_t i = 0; text[i] != '\0'; i++) {
        put(w, (uint8_t)text[i]);
    }
}

static void put_number(struct writer *w, uint32_t number)
{
    uint32_t unit = 1;

    while (number / unit >= 10) {
        unit *= 10;
    }
    for (; unit != 0; unit /= 10) {
        put(w, (uint8_t)('0' + number / unit % 10));
    }
}

/* The length of the UTF-8 character at the start of the text, or 0 if it is not one. The
 * table is table 3-7 of the Unicode standard. */
static uint32_t character(const uint8_t *text, uint32_t length)
{
    static const struct {
        uint8_t first, last; /* the first byte */
        uint8_t low, high;   /* the second byte. Later ones are from 0x80 to 0xbf */
        uint8_t size;
    } kinds[] = {
        {0xc2, 0xdf, 0x80, 0xbf, 2}, {0xe0, 0xe0, 0xa0, 0xbf, 3}, {0xe1, 0xec, 0x80, 0xbf, 3},
        {0xed, 0xed, 0x80, 0x9f, 3}, {0xee, 0xef, 0x80, 0xbf, 3}, {0xf0, 0xf0, 0x90, 0xbf, 4},
        {0xf1, 0xf3, 0x80, 0xbf, 4}, {0xf4, 0xf4, 0x80, 0x8f, 4},
    };
    uint32_t kind = 0;

    if (text[0] < 0x80) {
        return 1;
    }
    while (kind < sizeof kinds / sizeof kinds[0] && text[0] > kinds[kind].last) {
        kind++;
    }
    if (kind == sizeof kinds / sizeof kinds[0] || text[0] < kinds[kind].first
        || kinds[kind].size > length || text[1] < kinds[kind].low || text[1] > kinds[kind].high) {
        return 0;
    }
    for (uint32_t i = 2; i < kinds[kind].size; i++) {
        if ((text[i] & 0xc0) != 0x80) {
            return 0;
        }
    }
    return kinds[kind].size;
}

/* The inside of a JSON string. The agent chose the text, so nothing in it may end the string. */
static void put_string(struct writer *w, const uint8_t *text, uint32_t length)
{
    static const char digits[] = "0123456789abcdef";

    for (uint32_t at = 0; at < length;) {
        const uint32_t size = character(text + at, length - at);
        const uint8_t byte = text[at];

        if (size == 0) {
            put_text(w, "\\ufffd");
            at++;
        } else if (byte < ' ' || byte == '"' || byte == '\\') {
            put_text(w, "\\u00");
            put(w, (uint8_t)digits[byte >> 4]);
            put(w, (uint8_t)digits[byte & 15]);
            at++;
        } else {
            for (uint32_t i = 0; i < size; i++) {
                put(w, text[at++]);
            }
        }
    }
}

static void put_body(struct writer *w, const char *model, const uint8_t *prompt, uint32_t length)
{
    put_text(w, "{\"model\":\"");
    put_text(w, model);
    put_text(w, "\",\"max_tokens\":" MAX_TOKENS ",\"messages\":[{\"role\":\"user\",\"content\":\"");
    put_string(w, prompt, length);
    put_text(w, "\"}]}");
}

static bool is_plain(const char *text, uint32_t room)
{
    for (uint32_t i = 0; i < room; i++) {
        if (text[i] == '\0') {
            return i > 0;
        }
        if (text[i] <= ' ' || text[i] > '~' || text[i] == '"' || text[i] == '\\') {
            return false;
        }
    }
    return false;
}

bool http_settings_valid(const struct agentic_provider *p)
{
    return is_plain(p->host, sizeof p->host) && is_plain(p->path, sizeof p->path)
           && is_plain(p->model, sizeof p->model) && is_plain(p->key, sizeof p->key)
           && p->root_length > 0 && p->root_length <= sizeof p->root;
}

uint32_t http_request(uint8_t *to, uint32_t room, const struct agentic_provider *provider,
                      const uint8_t *prompt, uint32_t length)
{
    struct writer body = {NULL, 0, 0, false};
    struct writer w = {to, room, 0, false};

    put_body(&body, provider->model, prompt, length);
    put_text(&w, "POST ");
    put_text(&w, provider->path);
    put_text(&w, " HTTP/1.1\r\nHost: ");
    put_text(&w, provider->host);
    put_text(&w, "\r\nAuthorization: Bearer ");
    put_text(&w, provider->key);
    put_text(&w, "\r\nContent-Type: application/json\r\nConnection: close\r\nContent-Length: ");
    put_number(&w, body.length);
    put_text(&w, "\r\n\r\n");
    put_body(&w, provider->model, prompt, length);
    return w.full ? 0 : w.length;
}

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

void http_start(struct http_answer *a)
{
    json_start(&a->json);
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

static enum http_state end(const struct http_answer *a)
{
    return a->status == 200 && json_done(&a->json) ? HTTP_DONE : HTTP_BAD;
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
        http_start(a); /* the real answer follows */
        return HTTP_MORE;
    }
    /* Without either, only the end of the connection would show whether all of it came. With
     * both, nobody can say which is right. */
    if (a->status != 200 || a->chunked == a->has_length) {
        return HTTP_BAD;
    }
    a->part = a->chunked ? CHUNK_SIZE : BODY;
    return !a->chunked && a->left == 0 ? end(a) : HTTP_MORE;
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
        return a->line_length == 0 ? end(a) : HTTP_MORE;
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
    if (!json_take(&a->json, byte)) {
        return HTTP_BAD;
    }
    if (--a->left > 0) {
        return HTTP_MORE;
    }
    if (a->part == BODY) {
        return end(a);
    }
    a->part = CHUNK_END;
    return HTTP_MORE;
}

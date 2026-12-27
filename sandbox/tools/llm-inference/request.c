/* See request.h. */

#include <stddef.h>

#include "../tls/writer.h"
#include "request.h"

/* The most that the model may write, in tokens. The agent can use at most 4064 bytes of it, but
 * some models think first, and that counts too. */
#define MAX_TOKENS "8000"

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

bool request_settings_valid(const struct agentic_provider *p)
{
    return is_plain(p->host, sizeof p->host) && is_plain(p->path, sizeof p->path)
           && is_plain(p->model, sizeof p->model) && is_plain(p->key, sizeof p->key);
}

uint32_t request_write(uint8_t *to, uint32_t room, const struct agentic_provider *provider,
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

/* See writer.h. */

#include <stddef.h>

#include "writer.h"

void put(struct writer *w, uint8_t byte)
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

void put_text(struct writer *w, const char *text)
{
    for (uint32_t i = 0; text[i] != '\0'; i++) {
        put(w, (uint8_t)text[i]);
    }
}

void put_number(struct writer *w, uint32_t number)
{
    uint32_t unit = 1;

    while (number / unit >= 10) {
        unit *= 10;
    }
    for (; unit != 0; unit /= 10) {
        put(w, (uint8_t)('0' + number / unit % 10));
    }
}

bool is_plain(const char *text, uint32_t room)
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

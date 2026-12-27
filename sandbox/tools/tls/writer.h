/* Writes text into a buffer of a fixed size. */

#ifndef WRITER_H
#define WRITER_H

#include <stdbool.h>
#include <stdint.h>

struct writer {
    uint8_t *to; /* NULL to count only */
    uint32_t room;
    uint32_t length;
    bool full; /* something did not fit, and the text is of no use */
};

void put(struct writer *w, uint8_t byte);
void put_text(struct writer *w, const char *text);
void put_number(struct writer *w, uint32_t number);

/* Is this a text in an array of this size that can go into a header, a command or a string? That
 * is one of printable ASCII, without spaces, quotes or backslashes, that is not empty. */
bool is_plain(const char *text, uint32_t room);

#endif /* WRITER_H */

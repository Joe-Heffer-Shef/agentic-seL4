/*
 * Finds one string in a JSON text that arrives a byte at a time: the `content` of the
 * `message` in the first of the `choices`. That is where the provider puts what the model
 * wrote. The text can be of any length, and only the answer is kept.
 *
 * It accepts some texts that are not JSON, such as odd numbers. That can only lead to a wrong
 * answer, which the provider can give in any case.
 */

#ifndef JSON_H
#define JSON_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/link.h>

#define JSON_DEPTH 32u

struct json_answer {
    uint8_t state;
    bool found;
    uint8_t text[AGENTIC_LINK_DATA]; /* what does not fit is left out */
    uint32_t length;
    /* The rest is for json.c. */
    bool full;
    bool in_array[JSON_DEPTH];
    uint32_t depth;   /* how many objects and arrays are open */
    uint32_t on_path; /* how many of them, from the first, lead to the answer */
    bool selected;    /* the current member of the last of those does too */
    bool is_key;
    bool keep; /* the current string is the answer */
    uint32_t key_at;
    uint32_t digits;
    uint32_t unit;
    uint32_t high; /* the first half of a surrogate pair, or 0 */
};

void json_start(struct json_answer *j);
/* False if the text is not what it should be. */
bool json_take(struct json_answer *j, uint8_t byte);
/* The text is complete, and had an answer. */
bool json_done(const struct json_answer *j);

#endif /* JSON_H */

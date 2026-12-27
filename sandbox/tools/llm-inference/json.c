/* See json.h. */

#include <stddef.h>

#include "json.h"

enum {
    VALUE,
    VALUE_OR_END, /* after the start of an array */
    KEY,
    KEY_OR_END, /* after the start of an object */
    COLON,
    AFTER_VALUE,
    WORD, /* a number, true, false or null */
    STRING,
    ESCAPE,
    HEX,
    END,
    BROKEN
};

/* The way to the answer. NULL stands for the first element of an array. */
static const char *const path[] = {"choices", NULL, "message", "content"};
#define PATH_LENGTH 4u

#define REPLACEMENT 0xfffdu

void json_start(struct json_answer *j)
{
    j->state = VALUE;
    j->found = false;
    j->length = 0;
    j->full = false;
    j->depth = 0;
    j->on_path = 0;
    j->selected = false;
    j->is_key = false;
    j->keep = false;
    j->key_at = 0;
    j->digits = 0;
    j->unit = 0;
    j->high = 0;
}

/* Does the value that starts now lead to the answer, or is it the answer? */
static bool leads(const struct json_answer *j)
{
    return j->on_path == j->depth && (j->depth == 0 || j->selected);
}

static bool is_answer(const struct json_answer *j)
{
    return !j->found && j->depth == PATH_LENGTH && leads(j);
}

static uint8_t open(struct json_answer *j, bool array)
{
    if (j->depth == JSON_DEPTH) {
        return BROKEN;
    }
    if (j->depth < PATH_LENGTH && leads(j) && (path[j->depth] == NULL) == array) {
        j->on_path++;
    }
    j->in_array[j->depth++] = array;
    j->selected = array;
    return array ? VALUE_OR_END : KEY_OR_END;
}

static uint8_t close(struct json_answer *j)
{
    if (j->on_path == j->depth) {
        j->on_path--;
    }
    j->depth--;
    j->selected = false;
    return j->depth == 0 ? END : AFTER_VALUE;
}

static void keep(struct json_answer *j, const uint8_t *bytes, uint32_t count)
{
    if (!j->keep || j->full) {
        return;
    }
    if (count > AGENTIC_LINK_DATA - j->length) {
        j->full = true;
        return;
    }
    for (uint32_t i = 0; i < count; i++) {
        j->text[j->length++] = bytes[i];
    }
}

static void keep_character(struct json_answer *j, uint32_t c)
{
    if (c < 0x80) {
        const uint8_t one = (uint8_t)c;
        keep(j, &one, 1);
    } else if (c < 0x800) {
        const uint8_t two[] = {(uint8_t)(0xc0 | c >> 6), (uint8_t)(0x80 | (c & 63))};
        keep(j, two, sizeof two);
    } else if (c < 0x10000) {
        const uint8_t three[] = {(uint8_t)(0xe0 | c >> 12), (uint8_t)(0x80 | (c >> 6 & 63)),
                                 (uint8_t)(0x80 | (c & 63))};
        keep(j, three, sizeof three);
    } else {
        const uint8_t four[] = {(uint8_t)(0xf0 | c >> 18), (uint8_t)(0x80 | (c >> 12 & 63)),
                                (uint8_t)(0x80 | (c >> 6 & 63)), (uint8_t)(0x80 | (c & 63))};
        keep(j, four, sizeof four);
    }
}

/* The second half of a surrogate pair did not come. */
static void drop_high(struct json_answer *j)
{
    if (j->high != 0) {
        j->high = 0;
        keep_character(j, REPLACEMENT);
    }
}

/* A \u escape is complete. */
static void take_unit(struct json_answer *j)
{
    const uint32_t unit = j->unit;
    const uint32_t high = j->high;

    if (high != 0 && unit >= 0xdc00 && unit <= 0xdfff) {
        j->high = 0;
        keep_character(j, 0x10000 + ((high - 0xd800) << 10) + (unit - 0xdc00));
        return;
    }
    drop_high(j);
    if (unit >= 0xd800 && unit <= 0xdbff) {
        j->high = unit;
    } else {
        keep_character(j, unit >= 0xdc00 && unit <= 0xdfff ? REPLACEMENT : unit);
    }
}

static uint8_t start_string(struct json_answer *j, bool key)
{
    j->is_key = key;
    j->keep = !key && is_answer(j);
    if (key) {
        j->key_at = 0;
        /* A key matters only in an object on the way to the answer. */
        j->selected = j->on_path == j->depth;
    }
    return STRING;
}

static uint8_t end_string(struct json_answer *j)
{
    drop_high(j);
    if (j->is_key) {
        j->selected = j->selected && path[j->depth - 1][j->key_at] == '\0';
        return COLON;
    }
    j->found = j->found || j->keep;
    j->keep = false;
    return AFTER_VALUE;
}

/* A plain byte of a string. While `selected` holds, `key_at` is within the name. */
static uint8_t in_string(struct json_answer *j, uint8_t byte)
{
    if (byte == '"') {
        return end_string(j);
    }
    if (byte == '\\') {
        j->selected = j->selected && !j->is_key; /* the names have no escapes */
        return ESCAPE;
    }
    if (byte < ' ') {
        return BROKEN;
    }
    if (j->is_key && j->selected) {
        j->selected = path[j->depth - 1][j->key_at] == (char)byte;
        j->key_at += j->selected;
    }
    drop_high(j);
    keep(j, &byte, 1);
    return STRING;
}

static uint8_t in_escape(struct json_answer *j, uint8_t byte)
{
    static const char names[] = "\"\\/bfnrt";
    static const char values[] = "\"\\/\b\f\n\r\t";

    if (byte == 'u') {
        j->digits = 0;
        j->unit = 0;
        return HEX;
    }
    for (uint32_t i = 0; names[i] != '\0'; i++) {
        if (byte == (uint8_t)names[i]) {
            drop_high(j);
            keep_character(j, (uint8_t)values[i]);
            return STRING;
        }
    }
    return BROKEN;
}

static uint8_t in_hex(struct json_answer *j, uint8_t byte)
{
    uint32_t digit;

    if (byte >= '0' && byte <= '9') {
        digit = byte - (uint32_t)'0';
    } else if ((byte | 32) >= 'a' && (byte | 32) <= 'f') {
        digit = (byte | 32u) - 'a' + 10;
    } else {
        return BROKEN;
    }
    j->unit = j->unit << 4 | digit;
    if (++j->digits < 4) {
        return HEX;
    }
    take_unit(j);
    return STRING;
}

static bool in_word(uint8_t byte)
{
    return (byte >= '0' && byte <= '9') || ((byte | 32) >= 'a' && (byte | 32) <= 'z') || byte == '-'
           || byte == '+' || byte == '.';
}

static uint8_t start_value(struct json_answer *j, uint8_t byte)
{
    if (byte == '"') {
        return start_string(j, false);
    }
    if (byte == '{' || byte == '[') {
        return open(j, byte == '[');
    }
    if (!in_word(byte)) {
        return BROKEN;
    }
    /* A model that wrote nothing has `null` here. */
    j->found = j->found || is_answer(j);
    return WORD;
}

static uint8_t after_value(struct json_answer *j, uint8_t byte)
{
    if (j->depth == 0) {
        return BROKEN;
    }
    const bool array = j->in_array[j->depth - 1];

    if (byte == ',') {
        j->selected = false; /* only the first element of an array is on the way */
        return array ? VALUE : KEY;
    }
    return byte == (array ? ']' : '}') ? close(j) : BROKEN;
}

/* A byte outside strings and words, and not a space. */
static uint8_t between(struct json_answer *j, uint8_t byte)
{
    switch (j->state) {
    case VALUE_OR_END:
        return byte == ']' ? close(j) : start_value(j, byte);
    case VALUE:
        return start_value(j, byte);
    case KEY_OR_END:
        if (byte == '}') {
            return close(j);
        }
        return byte == '"' ? start_string(j, true) : BROKEN;
    case KEY:
        return byte == '"' ? start_string(j, true) : BROKEN;
    case COLON:
        return byte == ':' ? VALUE : BROKEN;
    case AFTER_VALUE:
        return after_value(j, byte);
    default:
        return BROKEN;
    }
}

bool json_take(struct json_answer *j, uint8_t byte)
{
    if (j->state == WORD && !in_word(byte)) {
        j->state = j->depth == 0 ? END : AFTER_VALUE;
    }
    switch (j->state) {
    case WORD:
        break;
    case STRING:
        j->state = in_string(j, byte);
        break;
    case ESCAPE:
        j->state = in_escape(j, byte);
        break;
    case HEX:
        j->state = in_hex(j, byte);
        break;
    default:
        if (byte != ' ' && byte != '\t' && byte != '\r' && byte != '\n') {
            j->state = between(j, byte);
        }
    }
    return j->state != BROKEN;
}

bool json_done(const struct json_answer *j)
{
    return j->state == END && j->found;
}

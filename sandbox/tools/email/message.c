/* See message.h. */

#include <agentic/link.h>

#include "message.h"

struct reader {
    const volatile uint8_t *data;
    uint64_t length;
    uint64_t at; /* how far it has been read */
};

/* Step over this text, if it comes next. */
static bool take_text(struct reader *m, const char *text)
{
    uint64_t n = 0;

    while (text[n] != '\0') {
        if (n >= m->length - m->at || m->data[m->at + n] != (uint8_t)text[n]) {
            return false;
        }
        n++;
    }
    m->at += n;
    return true;
}

static bool in_address(uint8_t c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '.'
           || c == '-' || c == '_' || c == '+';
}

/* The name or the domain of an address. False if it is empty. */
static bool take_part(struct reader *m)
{
    uint64_t start = m->at;

    while (m->at < m->length && in_address(m->data[m->at])) {
        m->at++;
    }
    return m->at > start;
}

/* One address, without a space or a comma that could start another. */
static bool take_address(struct reader *m)
{
    uint64_t start = m->at;

    return take_part(m) && take_text(m, "@") && take_part(m) && m->at - start <= MAX_RECIPIENT;
}

/* The rest of a line. False if it has a control character, or no end. */
static bool take_line(struct reader *m)
{
    while (m->at < m->length && m->data[m->at] >= ' ' && m->data[m->at] != 0x7f) {
        m->at++;
    }
    return take_text(m, "\n");
}

/* The text, which can be in any language: bytes above 0x7f pass. */
static bool take_body(struct reader *m)
{
    uint64_t start = m->at;

    for (; m->at < m->length; m->at++) {
        uint8_t c = m->data[m->at];
        if ((c < ' ' && c != '\n' && c != '\t') || c == 0x7f) {
            return false;
        }
    }
    return m->at > start;
}

bool message_read(struct message *to, const volatile uint8_t *data, uint64_t length)
{
    struct reader m = {data, length, 0};

    if (!take_text(&m, "To: ")) {
        return false;
    }
    to->to.start = m.at;
    if (!take_address(&m)) {
        return false;
    }
    to->to.length = m.at - to->to.start;
    if (!take_text(&m, "\n")) {
        return false;
    }
    to->subject = (struct part){m.at, 0};
    if (take_text(&m, "Subject: ")) {
        to->subject.start = m.at;
        if (!take_line(&m)) {
            return false;
        }
        to->subject.length = m.at - 1 - to->subject.start;
    }
    if (!take_text(&m, "\n")) {
        return false;
    }
    to->body.start = m.at;
    to->body.length = length - m.at;
    return take_body(&m);
}

bool message_accept(const volatile uint8_t *data, uint64_t length)
{
    struct message m;

    return message_read(&m, data, length)
           && agentic_remote_may_reach(data + m.to.start, m.to.length);
}

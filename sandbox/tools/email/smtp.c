/*
 * email in the agent image: hands each message to a mail account outside, by SMTP over TLS
 * (RFC 5321, RFC 6409 and RFC 8314). The password of the account is here and in no other domain.
 * tool.c describes the tool.
 *
 * The subject and the text are sent in base64. So nothing in them can end the message or add a
 * header, and no line is too long. The mail server adds the date, because this system does not
 * know it.
 */

#include <stddef.h>

#include "../tls/outside.h"
#include "../tls/writer.h"
#include "message.h"

#define SMTPS 465u

/* The text takes 78 bytes for each 57, and the subject 67 for each 39 or so, and together they
 * fit in a link page. The rest is for the other headers. */
#define ROOM (2u * AGENTIC_LINK_DATA + 1024u)
#define WORD 39u /* bytes of a subject on one line, which RFC 2047 limits to 76 characters */
#define LINE 57u /* bytes of the text in one line of 76 characters */

_Static_assert(sizeof((struct agentic_mail *)0)->host <= AGENTIC_STREAM_HOST, "a name fits");

/* What the server's next answer is about, in this order. */
enum step { GREETING, HELLO, LOGIN, SENDER, RECIPIENT, DATA, MESSAGE };

static const struct agentic_mail *account;
static enum step step;
static uint8_t text[ROOM];       /* the message, made at the start */
static uint32_t text_length;
static uint8_t command[768];     /* every other thing that is sent */
static char recipient[MAX_RECIPIENT + 1];
static uint32_t line_length;     /* of the server's current line, so far */
static uint32_t code;            /* the number at its start */
static bool last;                /* and whether it is the last line of the answer */

static bool valid(const struct agentic_private_pages *pages)
{
    account = &pages->mail;
    return is_plain(account->host, sizeof account->host)
           && is_plain(account->user, sizeof account->user)
           && is_plain(account->password, sizeof account->password)
           && is_plain(account->sender, sizeof account->sender);
}

static void put_base64(struct writer *w, const uint8_t *from, uint32_t length)
{
    static const char digits[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

    for (uint32_t at = 0; at < length; at += 3) {
        const uint32_t left = length - at;
        const uint32_t bits = (uint32_t)from[at] << 16
                              | (left > 1 ? (uint32_t)from[at + 1] << 8 : 0)
                              | (left > 2 ? (uint32_t)from[at + 2] : 0);
        put(w, (uint8_t)digits[bits >> 18]);
        put(w, (uint8_t)digits[bits >> 12 & 63]);
        put(w, (uint8_t)(left > 1 ? digits[bits >> 6 & 63] : '='));
        put(w, (uint8_t)(left > 2 ? digits[bits & 63] : '='));
    }
}

/* Encoded words, none of which ends inside a UTF-8 character. */
static void put_subject(struct writer *w, const uint8_t *from, uint32_t length)
{
    put_text(w, "Subject:");
    for (uint32_t at = 0; at < length;) {
        uint32_t count = length - at < WORD ? length - at : WORD;
        for (uint32_t back = 0;
             back < 3 && at + count < length && (from[at + count] & 0xc0) == 0x80; back++) {
            count--;
        }
        put_text(w, at == 0 ? " =?utf-8?B?" : "\r\n =?utf-8?B?");
        put_base64(w, from + at, count);
        put_text(w, "?=");
        at += count;
    }
    put_text(w, "\r\n");
}

/* The message as it goes to the server, with the line that ends it. */
static bool write_message(const struct message *m, const uint8_t *data)
{
    struct writer w = {text, sizeof text, 0, false};

    put_text(&w, "From: <");
    put_text(&w, account->sender);
    put_text(&w, ">\r\nTo: <");
    put_text(&w, recipient);
    put_text(&w, ">\r\n");
    if (m->subject.length > 0) {
        put_subject(&w, data + m->subject.start, (uint32_t)m->subject.length);
    }
    put_text(&w, "MIME-Version: 1.0\r\nContent-Type: text/plain; charset=utf-8\r\n"
                 "Content-Transfer-Encoding: base64\r\n\r\n");
    for (uint32_t at = 0; at < m->body.length; at += LINE) {
        const uint32_t left = (uint32_t)m->body.length - at;
        put_base64(&w, data + m->body.start + at, left < LINE ? left : LINE);
        put_text(&w, "\r\n");
    }
    put_text(&w, ".\r\n");
    text_length = w.length;
    return !w.full;
}

static bool begin(struct outside_call *call, const uint8_t *data, uint32_t length)
{
    struct message m;

    if (!message_read(&m, data, length)) {
        return false; /* it was accepted, so this cannot happen */
    }
    for (uint32_t i = 0; i < m.to.length; i++) {
        recipient[i] = (char)data[m.to.start + i];
    }
    recipient[m.to.length] = '\0';
    for (uint32_t i = 0; i < sizeof account->host; i++) {
        call->host[i] = account->host[i];
    }
    call->port = SMTPS;
    step = GREETING;
    line_length = 0;
    return write_message(&m, data);
}

/* The name of the user and the password, as RFC 4616 says. */
static void put_login(struct writer *w)
{
    static uint8_t plain[sizeof account->user + sizeof account->password];
    struct writer p = {plain, sizeof plain, 0, false};

    put(&p, 0);
    put_text(&p, account->user);
    put(&p, 0);
    put_text(&p, account->password);
    put_text(w, "AUTH PLAIN ");
    put_base64(w, plain, p.length);
    agentic_tool_wipe(plain, sizeof plain);
}

static void put_path(struct writer *w, const char *name, const char *address)
{
    put_text(w, name);
    put_text(w, ":<");
    put_text(w, address);
    put_text(w, ">");
}

/* The server has agreed to the last step. Send the next one. */
static enum outside_state go_on(struct outside_call *call)
{
    struct writer w = {command, sizeof command, 0, false};

    switch (step) {
    case GREETING:
        put_text(&w, "EHLO [127.0.0.1]"); /* this system has no name */
        break;
    case HELLO:
        put_login(&w);
        break;
    case LOGIN:
        put_path(&w, "MAIL FROM", account->sender);
        break;
    case SENDER:
        put_path(&w, "RCPT TO", recipient);
        break;
    case RECIPIENT:
        put_text(&w, "DATA");
        break;
    case DATA:
        call->send = text;
        call->send_length = text_length;
        call->unsure = true;
        step = MESSAGE;
        return OUTSIDE_MORE;
    case MESSAGE:
        return OUTSIDE_DONE; /* the message is the server's now */
    }
    put_text(&w, "\r\n");
    call->send = command;
    call->send_length = w.length;
    step++;
    return w.full ? OUTSIDE_FAILED : OUTSIDE_MORE;
}

/* An answer has one or more lines, each with the same number. */
static enum outside_state take(struct outside_call *call, uint8_t byte)
{
    static const uint32_t wanted[] = {220, 250, 235, 250, 250, 354, 250};

    if (byte != '\n') {
        const uint32_t at = line_length;
        if (at < 4) {
            line_length++;
        }
        if (at == 0) {
            code = 0;
            last = true;
        }
        if (at < 3) {
            code = code * 10 + (uint32_t)(byte - '0'); /* nonsense gives no wanted number */
        } else if (at == 3) {
            last = byte != '-';
        }
        return OUTSIDE_MORE;
    }
    const bool good = line_length >= 3 && code == wanted[step];
    line_length = 0;
    if (!good) {
        if (code >= 400 && code < 600) {
            call->unsure = false; /* the server has refused it */
        }
        return OUTSIDE_FAILED;
    }
    return last ? go_on(call) : OUTSIDE_MORE;
}

static void wipe(void)
{
    agentic_tool_wipe(command, sizeof command);
    agentic_tool_wipe(text, sizeof text);
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    static const struct outside_protocol protocol = {valid, begin, take, wipe};

    outside_handle(&protocol, message_accept, badge, arg, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "email",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = outside_abort,
    .wake = outside_wake,
    .tick = outside_tick,
};

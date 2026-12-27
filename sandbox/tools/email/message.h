/*
 * The messages that email takes:
 *
 *   To: <one address>
 *   Subject: <text>        (this line may be left out)
 *
 *   <text>
 *
 * There are no other headers, so a client cannot add a hidden recipient or give itself another
 * sender.
 */

#ifndef MESSAGE_H
#define MESSAGE_H

#include <stdbool.h>
#include <stdint.h>

#define MAX_RECIPIENT 254u /* RFC 5321, without the angle brackets */

struct part {
    uint64_t start;
    uint64_t length;
};
struct message {
    struct part to;
    struct part subject; /* empty if there is none */
    struct part body;
};

/* Find the parts. False if it is not such a message. */
bool message_read(struct message *to, const volatile uint8_t *data, uint64_t length);

/* For agentic_remote_start: a message of this kind, to someone whom the policy allows. */
bool message_accept(const volatile uint8_t *data, uint64_t length);

#endif /* MESSAGE_H */

/*
 * TCP connections to the gateway, over IP packets on the serial line. lwIP does the
 * protocol work. Each request to web-fetch or email has a connection of its own, which carries
 * one message in each direction (frames.h). relay.h is for llm-inference.
 *
 * This code and lwIP read bytes from outside. Nothing that they do is trusted to keep a
 * secret or to be correct (docs/proposals/networking.md).
 */

#ifndef STACK_H
#define STACK_H

#include <stdint.h>

#include <agentic/link.h>

/* The addresses at the two ends of the line, and the gateway's port for the first service.
 * evaluation/gateway.py repeats them. */
#define STACK_ADDRESS "10.0.2.15"
#define STACK_GATEWAY "10.0.2.2"
#define STACK_FIRST_PORT 4700u

/* Called once for each request that stack_send was given, unless a later request to the same
 * service comes first. */
typedef void (*stack_answer_t)(uint32_t service, uint32_t number, uint32_t status,
                               const uint8_t *data, uint32_t length);

/* The caller also provides sio_send and sio_tryread, which lwIP uses to reach the line. */
void stack_start(stack_answer_t answer);
void stack_send(uint32_t service, uint32_t number, const uint8_t *data, uint32_t length);
/* Take in the bytes that have arrived. */
void stack_receive(void);
/* A second has passed. Without this, nothing that was lost on the line is sent again. */
void stack_tick(void);
/* Fail every request that has no answer yet. */
void stack_stop(void);

#endif /* STACK_H */

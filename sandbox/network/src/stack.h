/*
 * lwIP, which does the TCP/IP protocol work, over IP packets on the serial line.
 *
 * lwIP reads bytes from outside. Nothing that it does is trusted to keep a secret or to be correct
 * (docs/proposals/networking.md).
 */

#ifndef STACK_H
#define STACK_H

/* The addresses at the two ends of the line. The far end passes the packets on, and answers
 * look-ups of names. evaluation/ip_line.py plays it in the tests. */
#define STACK_ADDRESS "10.0.2.15"
#define STACK_GATEWAY "10.0.2.2"

/* The caller also provides sio_send and sio_tryread, which lwIP uses to reach the line. */
void stack_start(void);
/* Take in the bytes that have arrived. */
void stack_receive(void);
/* A second has passed. Without this, nothing that was lost on the line is sent again. */
void stack_tick(void);

#endif /* STACK_H */

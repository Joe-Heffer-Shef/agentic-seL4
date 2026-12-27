/*
 * Passes the bytes of a tool server's own connection on, in both directions, over TCP to the
 * gateway. The server encrypts them, and this domain does not know what they are. One server,
 * llm-inference, has this so far.
 */

#ifndef RELAY_H
#define RELAY_H

#include <agentic/stream.h>

/* After stack_start. `to` is the page that this domain writes, and `wake` signals the server. */
void relay_start(struct agentic_stream_page *to, const struct agentic_stream_page *from,
                 void (*wake)(void));
/* The server has signalled: it may have begun or ended a connection, or moved bytes. */
void relay_look(void);
/* No more packets can be sent. */
void relay_stop(void);

#endif /* RELAY_H */

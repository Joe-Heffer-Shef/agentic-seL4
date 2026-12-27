/*
 * Passes the bytes of each tool server's own connection on, in both directions, over TCP to the
 * server outside that it names. The tool servers encrypt them, and this domain does not know what
 * they are.
 */

#ifndef RELAY_H
#define RELAY_H

#include <stdint.h>

#include <agentic/stream.h>

/* After stack_start, once for each service. `to` is the page that this domain writes, and `wake`
 * signals the tool server of a service. */
void relay_start(uint32_t service, struct agentic_stream_page *to,
                 const struct agentic_stream_page *from, void (*wake)(uint32_t service));
/* The tool server has signalled: it may have begun or ended a connection, or moved bytes. */
void relay_look(uint32_t service);
/* No more packets can be sent. */
void relay_stop(void);

#endif /* RELAY_H */

/*
 * Compiled by nobody: only the proofs in this directory read this file. It gives the part that the networked
 * tools share a name of its own there.
 */
#include "../../sandbox/tools/include/agentic/link.h"

/* What a pointer to a function in remote.c can stand for. Nothing is said about either. */
bool any_accept(const volatile uint8_t *data, uint64_t length);
void any_notify(void);

#include "../../sandbox/network/src/remote.c"

/* What lwIP needs to know about the compiler and the platform. */

#ifndef CC_H
#define CC_H

/* A failed check stops the domain with a fault, which its supervisor is told about. The
 * library's abort() could go on running at the priority of a tool server. */
#define LWIP_PLATFORM_ASSERT(message) __builtin_trap()
#define LWIP_PLATFORM_DIAG(message)

#endif /* CC_H */

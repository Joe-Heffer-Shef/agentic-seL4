/*
 * One TLS connection at a time, from a tool server to one outside. This is all that the rest
 * of the tools know of the TLS library, so that another library can take its place.
 *
 * Nothing here waits. A call that needs more bytes from the other side returns TLS_WAIT, and
 * the caller tries again when some have come.
 */

#ifndef TLS_H
#define TLS_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/private.h>

/* How the encrypted bytes leave and arrive. Each returns how many bytes it moved. */
struct tls_line {
    uint32_t (*put)(const uint8_t *from, uint32_t length);
    uint32_t (*take)(uint8_t *to, uint32_t room);
    bool (*closed)(void); /* no more bytes will arrive */
};

enum tls_result { TLS_OK, TLS_WAIT, TLS_FAILED };

/* Once, before anything else. The arguments have to last. False if the random numbers are not
 * there, or the library does not accept the settings. */
bool tls_start(const struct agentic_trust *trust, const struct agentic_seed *seed,
               const struct tls_line *line);
/* Begin a connection to a server with a certificate for this name. Reading and writing do the handshake first. */
bool tls_open(const char *host);
/* Send some of the bytes. After TLS_WAIT, call it again with the same ones. */
enum tls_result tls_write(const uint8_t *from, uint32_t length, uint32_t *count);
enum tls_result tls_read(uint8_t *to, uint32_t room, uint32_t *count);
/* Forget the connection and its keys. */
void tls_close(void);
/* A second has passed. */
void tls_second(void);

#endif /* TLS_H */

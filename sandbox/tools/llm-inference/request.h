/* The request to the model's provider. No kernel calls and no TLS, so that host tests can cover it. */

#ifndef REQUEST_H
#define REQUEST_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/link.h>
#include <agentic/private.h>

/* A prompt byte takes at most six bytes. The rest is for the headers and the settings. */
#define REQUEST_ROOM (6u * AGENTIC_LINK_DATA + 1280u)

/* Are the settings complete and safe to put in a request? */
bool request_settings_valid(const struct agentic_provider *provider);

/* Write the request. Returns its length, or 0 if it does not fit. */
uint32_t request_write(uint8_t *to, uint32_t room, const struct agentic_provider *provider,
                       const uint8_t *prompt, uint32_t length);

#endif /* REQUEST_H */

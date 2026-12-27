/* In place of the TLS library, for host tests of the networked tools: it encrypts
 * nothing. */

#include "../tools/tls/tls.h"

static const struct tls_line *line;
static bool open;

bool tls_start(const struct agentic_trust *trust, const struct agentic_seed *seed,
               const struct tls_line *bytes)
{
    line = bytes;
    return seed->ready == 1 && trust->roots_length > 0;
}

bool tls_open(const char *host)
{
    (void)host;
    open = true;
    return true;
}

static enum tls_result result(uint32_t count)
{
    if (count > 0) {
        return TLS_OK;
    }
    return line->closed() ? TLS_FAILED : TLS_WAIT;
}

enum tls_result tls_write(const uint8_t *from, uint32_t length, uint32_t *count)
{
    *count = open ? line->put(from, length) : 0;
    return result(*count);
}

enum tls_result tls_read(uint8_t *to, uint32_t room, uint32_t *count)
{
    *count = open ? line->take(to, room) : 0;
    return result(*count);
}

void tls_close(void)
{
    open = false;
}

void tls_second(void)
{
}

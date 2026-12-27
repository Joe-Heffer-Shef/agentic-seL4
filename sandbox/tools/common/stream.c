/* Both ends of agentic/stream.h. Neither side trusts what the other writes: a count that makes
 * no sense stops the stream, and never leads outside the page. */

#include <agentic/stream.h>

void agentic_stream_begin(struct agentic_stream_page *mine, uint32_t connection)
{
    mine->connection = 0;
    mine->closed = 0;
    mine->put = 0;
    mine->taken = 0;
    mine->connection = connection;
}

void agentic_stream_call(struct agentic_stream_page *mine, uint32_t connection,
                         const char host[AGENTIC_STREAM_HOST], uint32_t port)
{
    mine->connection = 0;
    for (uint32_t i = 0; i < AGENTIC_STREAM_HOST; i++) {
        mine->host[i] = host[i];
    }
    mine->port = port;
    agentic_stream_begin(mine, connection);
}

uint32_t agentic_stream_put(struct agentic_stream_page *mine,
                            const struct agentic_stream_page *theirs, const uint8_t *from,
                            uint32_t length)
{
    const uint32_t put = mine->put;
    /* Until the other side has begun this connection, it has taken nothing from it. */
    const uint32_t used = put - (theirs->connection == mine->connection ? theirs->taken : 0);
    const uint32_t room = used <= AGENTIC_STREAM_DATA ? AGENTIC_STREAM_DATA - used : 0;
    const uint32_t count = length < room ? length : room;

    for (uint32_t i = 0; i < count; i++) {
        mine->data[(put + i) % AGENTIC_STREAM_DATA] = from[i];
    }
    mine->put = put + count;
    return count;
}

uint32_t agentic_stream_peek(const struct agentic_stream_page *mine,
                             const struct agentic_stream_page *theirs, uint8_t *to, uint32_t room)
{
    const uint32_t taken = mine->taken;
    const uint32_t ready = theirs->put - taken;
    const uint32_t count = ready < room ? ready : room;

    if (theirs->connection != mine->connection || ready > AGENTIC_STREAM_DATA) {
        return 0;
    }
    for (uint32_t i = 0; i < count; i++) {
        to[i] = theirs->data[(taken + i) % AGENTIC_STREAM_DATA];
    }
    return count;
}

void agentic_stream_taken(struct agentic_stream_page *mine, uint32_t length)
{
    mine->taken += length;
}

/* See relay.h. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <lwip/dns.h>
#include <lwip/pbuf.h>
#include <lwip/tcp.h>

#include <agentic/link.h>

#include "relay.h"

#define POLL_INTERVAL 2u /* in units of half a second */

struct relay {
    uint32_t service;
    struct agentic_stream_page *out;
    const struct agentic_stream_page *in;
    char host[AGENTIC_STREAM_HOST]; /* our copy, which the tool server cannot change */
    u16_t port;
    bool looking_up;      /* the address of `host` */
    struct tcp_pcb *pcb;  /* NULL if there is no connection */
    struct pbuf *waiting; /* has arrived, and the tool server has had no room for it */
    bool ended;           /* no more will arrive */
};

_Static_assert(MEMP_NUM_TCP_PCB >= AGENTIC_LINK_SERVICES, "a connection for each service");

static struct relay relays[AGENTIC_LINK_SERVICES];
static void (*wake_server)(uint32_t service);
static bool stopped;

/* End the connection with a reset, which frees it at once. Closing it in the usual way would need
 * the other end's help, and one that gives none would soon leave no connection free. Returns what
 * an lwIP callback has to return after this. */
static err_t drop(struct relay *r)
{
    struct tcp_pcb *old = r->pcb;

    r->looking_up = false;
    if (r->waiting != NULL) {
        (void)pbuf_free(r->waiting);
        r->waiting = NULL;
    }
    if (old == NULL) {
        return ERR_OK;
    }
    r->pcb = NULL;
    tcp_err(old, NULL); /* tcp_abort calls it */
    tcp_abort(old);
    return ERR_ABRT;
}

/* From the tool server to TCP, which keeps a copy. */
static void send(struct relay *r)
{
    static uint8_t bytes[512];

    for (;;) {
        uint32_t room = tcp_sndbuf(r->pcb);
        uint32_t count =
            agentic_stream_peek(r->out, r->in, bytes, room < sizeof bytes ? room : sizeof bytes);
        if (count == 0 || tcp_write(r->pcb, bytes, (u16_t)count, TCP_WRITE_FLAG_COPY) != ERR_OK) {
            break; /* on_sent or on_poll tries again */
        }
        agentic_stream_taken(r->out, count);
    }
    /* If there is no memory for this now, TCP's timer does it later. */
    (void)tcp_output(r->pcb);
}

/* From outside to the tool server. TCP asks for more only when that has taken this. */
static void deliver(struct relay *r)
{
    while (r->waiting != NULL) {
        uint32_t count = agentic_stream_put(r->out, r->in, r->waiting->payload, r->waiting->len);
        if (r->pcb != NULL) {
            tcp_recved(r->pcb, (u16_t)count);
        }
        if (count < r->waiting->len) {
            (void)pbuf_remove_header(r->waiting, count); /* it is no longer than the packet */
            return;
        }
        struct pbuf *rest = pbuf_dechain(r->waiting);
        (void)pbuf_free(r->waiting);
        r->waiting = rest;
    }
    if (r->ended) {
        r->out->closed = 1;
    }
}

/* Move what can be moved, and tell the tool server if that was anything. */
static void move(struct relay *r)
{
    const uint32_t put = r->out->put, taken = r->out->taken, closed = r->out->closed;

    if (r->out->connection == 0) {
        return;
    }
    if (r->pcb != NULL && !r->ended && r->pcb->state == ESTABLISHED) {
        send(r);
    }
    deliver(r);
    if (r->out->put != put || r->out->taken != taken || r->out->closed != closed) {
        wake_server(r->service);
    }
}

static err_t on_connected(void *arg, struct tcp_pcb *from, err_t error)
{
    (void)from;
    (void)error; /* lwIP always gives ERR_OK, and calls on_error if it failed */
    move(arg);
    return ERR_OK;
}

static err_t on_sent(void *arg, struct tcp_pcb *from, u16_t length)
{
    (void)from;
    (void)length;
    move(arg);
    return ERR_OK;
}

static err_t on_poll(void *arg, struct tcp_pcb *from)
{
    (void)from;
    move(arg);
    return ERR_OK;
}

static err_t on_received(void *arg, struct tcp_pcb *from, struct pbuf *packet, err_t error)
{
    struct relay *r = arg;

    (void)from;
    (void)error; /* always ERR_OK */
    if (packet == NULL) {
        r->ended = true;
    } else if (r->waiting == NULL) {
        r->waiting = packet;
    } else {
        pbuf_cat(r->waiting, packet); /* no more than a window of them */
    }
    move(r);
    return ERR_OK;
}

/* The connection is gone already. What has arrived still goes to the tool server. */
static void on_error(void *arg, err_t error)
{
    struct relay *r = arg;

    (void)error;
    r->pcb = NULL;
    r->ended = true;
    move(r);
}

/* False if there is no memory or no way there. */
static bool connect_to(struct relay *r, const ip_addr_t *address)
{
    r->pcb = tcp_new();
    if (r->pcb == NULL) {
        return false;
    }
    tcp_arg(r->pcb, r);
    tcp_recv(r->pcb, on_received);
    tcp_sent(r->pcb, on_sent);
    tcp_err(r->pcb, on_error);
    tcp_poll(r->pcb, on_poll, POLL_INTERVAL);
    if (tcp_connect(r->pcb, address, r->port, on_connected) != ERR_OK) {
        (void)drop(r); /* not in a callback */
        return false;
    }
    return true;
}

static bool same_name(const char *a, const char *b)
{
    while (*a != '\0' && *a == *b) {
        a++;
        b++;
    }
    return *a == *b;
}

/* The tool server may have given up on this name, and even be waiting for another. `address` is
 * NULL if the name has none. */
static void on_found(const char *name, const ip_addr_t *address, void *arg)
{
    struct relay *r = arg;

    if (!r->looking_up || !same_name(name, r->host)) {
        return;
    }
    r->looking_up = false;
    r->ended = address == NULL || !connect_to(r, address);
    move(r);
}

/* False if that cannot work. */
static bool look_up(struct relay *r)
{
    ip_addr_t address;

    for (uint32_t i = 0; i < sizeof r->host; i++) {
        r->host[i] = r->in->host[i];
    }
    r->port = (u16_t)r->in->port;
    if (stopped || r->host[sizeof r->host - 1] != '\0') {
        return false;
    }
    switch (dns_gethostbyname(r->host, &address, on_found, r)) {
    case ERR_OK: /* known from before */
        return connect_to(r, &address);
    case ERR_INPROGRESS:
        r->looking_up = true;
        return true;
    default:
        return false;
    }
}

void relay_start(uint32_t service, struct agentic_stream_page *to,
                 const struct agentic_stream_page *from, void (*wake)(uint32_t service))
{
    relays[service].service = service;
    relays[service].out = to;
    relays[service].in = from;
    wake_server = wake;
}

void relay_look(uint32_t service)
{
    struct relay *r = &relays[service];
    const uint32_t wanted = r->in->connection;

    if (wanted != r->out->connection) {
        (void)drop(r); /* not in a callback */
        agentic_stream_begin(r->out, wanted);
        r->ended = wanted != 0 && !look_up(r);
    }
    move(r);
}

void relay_stop(void)
{
    stopped = true;
    for (uint32_t s = 0; s < AGENTIC_LINK_SERVICES; s++) {
        (void)drop(&relays[s]); /* not in a callback */
        relays[s].ended = true;
        move(&relays[s]);
    }
}

/* See relay.h. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <lwip/netif.h>
#include <lwip/pbuf.h>
#include <lwip/tcp.h>

#include <agentic/link.h>

#include "relay.h"
#include "stack.h"

#define POLL_INTERVAL 2u /* in units of half a second */

static struct agentic_stream_page *page_out;
static const struct agentic_stream_page *page_in;
static void (*wake_server)(void);

static struct tcp_pcb *pcb;    /* NULL if there is no connection to the gateway */
static struct pbuf *waiting;   /* has arrived, and the server has had no room for it */
static bool ended;             /* the gateway has nothing more to send */
static bool stopped;

/* As drop() in stack.c, with a reset. */
static err_t drop(void)
{
    struct tcp_pcb *old = pcb;

    if (waiting != NULL) {
        (void)pbuf_free(waiting);
        waiting = NULL;
    }
    if (old == NULL) {
        return ERR_OK;
    }
    pcb = NULL;
    tcp_err(old, NULL); /* tcp_abort calls it */
    tcp_abort(old);
    return ERR_ABRT;
}

/* From the server to TCP, which keeps a copy. */
static void send(void)
{
    static uint8_t bytes[512];

    for (;;) {
        uint32_t room = tcp_sndbuf(pcb);
        uint32_t count = agentic_stream_peek(page_out, page_in, bytes,
                                             room < sizeof bytes ? room : sizeof bytes);
        if (count == 0 || tcp_write(pcb, bytes, (u16_t)count, TCP_WRITE_FLAG_COPY) != ERR_OK) {
            break; /* on_sent or on_poll tries again */
        }
        agentic_stream_taken(page_out, count);
    }
    /* If there is no memory for this now, TCP's timer does it later. */
    (void)tcp_output(pcb);
}

/* From the gateway to the server. TCP asks for more only when the server has taken this. */
static void deliver(void)
{
    while (waiting != NULL) {
        uint32_t count = agentic_stream_put(page_out, page_in, waiting->payload, waiting->len);
        if (pcb != NULL) {
            tcp_recved(pcb, (u16_t)count);
        }
        if (count < waiting->len) {
            (void)pbuf_remove_header(waiting, count); /* it is no longer than the packet */
            return;
        }
        struct pbuf *rest = pbuf_dechain(waiting);
        (void)pbuf_free(waiting);
        waiting = rest;
    }
    if (ended) {
        page_out->closed = 1;
    }
}

/* Move what can be moved, and tell the server if that was anything. */
static void move(void)
{
    const uint32_t put = page_out->put, taken = page_out->taken, closed = page_out->closed;

    if (page_out->connection == 0) {
        return;
    }
    if (pcb != NULL && !ended && pcb->state == ESTABLISHED) {
        send();
    }
    deliver();
    if (page_out->put != put || page_out->taken != taken || page_out->closed != closed) {
        wake_server();
    }
}

static err_t on_connected(void *arg, struct tcp_pcb *from, err_t error)
{
    (void)arg;
    (void)from;
    (void)error; /* lwIP always gives ERR_OK, and calls on_error if it failed */
    move();
    return ERR_OK;
}

static err_t on_sent(void *arg, struct tcp_pcb *from, u16_t length)
{
    (void)arg;
    (void)from;
    (void)length;
    move();
    return ERR_OK;
}

static err_t on_poll(void *arg, struct tcp_pcb *from)
{
    (void)arg;
    (void)from;
    move();
    return ERR_OK;
}

static err_t on_received(void *arg, struct tcp_pcb *from, struct pbuf *packet, err_t error)
{
    (void)arg;
    (void)from;
    (void)error; /* always ERR_OK */
    if (packet == NULL) {
        ended = true;
    } else if (waiting == NULL) {
        waiting = packet;
    } else {
        pbuf_cat(waiting, packet); /* no more than a window of them */
    }
    move();
    return ERR_OK;
}

/* The connection is gone already. What has arrived still goes to the server. */
static void on_error(void *arg, err_t error)
{
    (void)arg;
    (void)error;
    pcb = NULL;
    ended = true;
    move();
}

static bool connect_to_gateway(void)
{
    ip4_addr_t gateway;

    pcb = stopped ? NULL : tcp_new();
    if (pcb == NULL) {
        return false;
    }
    tcp_recv(pcb, on_received);
    tcp_sent(pcb, on_sent);
    tcp_err(pcb, on_error);
    tcp_poll(pcb, on_poll, POLL_INTERVAL);
    /* The address is a constant, so this cannot fail. */
    (void)ip4addr_aton(STACK_GATEWAY, &gateway);
    if (tcp_connect(pcb, &gateway, STACK_FIRST_PORT + AGENTIC_LINK_INFERENCE, on_connected)
        != ERR_OK) {
        (void)drop(); /* not in a callback */
        return false;
    }
    return true;
}

void relay_start(struct agentic_stream_page *to, const struct agentic_stream_page *from,
                 void (*wake)(void))
{
    page_out = to;
    page_in = from;
    wake_server = wake;
}

void relay_look(void)
{
    const uint32_t wanted = page_in->connection;

    if (wanted != page_out->connection) {
        (void)drop(); /* not in a callback */
        agentic_stream_begin(page_out, wanted);
        ended = wanted != 0 && !connect_to_gateway();
    }
    move();
}

void relay_stop(void)
{
    stopped = true;
    (void)drop(); /* not in a callback */
    ended = true;
    move();
}

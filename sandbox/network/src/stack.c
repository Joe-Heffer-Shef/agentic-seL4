/* TCP connections to the gateway, with lwIP. See stack.h. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <lwip/init.h>
#include <lwip/ip4.h>
#include <lwip/netif.h>
#include <lwip/pbuf.h>
#include <lwip/sys.h>
#include <lwip/tcp.h>
#include <lwip/timeouts.h>
#include <netif/slipif.h>

#include "frames.h"
#include "stack.h"

#define TICK 250u /* milliseconds: how often TCP looks at its timers */
#define TICKS_PER_SECOND 4u
#define POLL_INTERVAL 4u /* in units of half a second */

struct connection {
    struct tcp_pcb *pcb; /* NULL if there is none */
    uint32_t service;
    uint32_t number;
    uint32_t length;  /* of the request, with its header */
    uint32_t written; /* how much of it TCP has */
    uint8_t request[FRAME_HEADER + AGENTIC_LINK_DATA];
    struct frame_receiver receiver;
};

_Static_assert(MEMP_NUM_TCP_PCB >= AGENTIC_LINK_SERVICES, "a connection for each service");

static struct connection connections[AGENTIC_LINK_SERVICES];
static struct netif line;
static stack_answer_t give_answer;
static uint32_t now; /* milliseconds, from the clock domain's signals */

u32_t sys_now(void)
{
    return now;
}

/* End the connection with a reset, which frees it at once. Closing it in the usual way would
 * need the gateway's help, and one that gives none would soon leave no connection free.
 * Returns what an lwIP callback has to return after this. */
static err_t drop(struct connection *c)
{
    struct tcp_pcb *pcb = c->pcb;

    c->pcb = NULL;
    tcp_err(pcb, NULL); /* tcp_abort calls it */
    tcp_abort(pcb);
    return ERR_ABRT;
}

static err_t fail(struct connection *c)
{
    err_t result = drop(c);

    give_answer(c->service, c->number, AGENTIC_TOOL_FAILED, NULL, 0);
    return result;
}

static err_t succeed(struct connection *c)
{
    err_t result = drop(c);

    give_answer(c->service, c->number, frame_status(&c->receiver), c->receiver.data,
                frame_length(&c->receiver));
    return result;
}

/* Give TCP as much of the request as it takes. It refers to our copy until the gateway has
 * acknowledged it, and a new request replaces the copy only after drop(). */
static void push(struct connection *c)
{
    uint32_t length = c->length - c->written;

    if (length > tcp_sndbuf(c->pcb)) {
        length = tcp_sndbuf(c->pcb);
    }
    if (length == 0 || tcp_write(c->pcb, c->request + c->written, (u16_t)length, 0) != ERR_OK) {
        return; /* on_sent or on_poll tries again */
    }
    c->written += length;
    /* If there is no memory for this now, TCP's timer does it later. */
    (void)tcp_output(c->pcb);
}

static err_t on_connected(void *arg, struct tcp_pcb *pcb, err_t error)
{
    (void)pcb;
    (void)error; /* lwIP always gives ERR_OK, and calls on_error if it failed */
    push(arg);
    return ERR_OK;
}

static err_t on_sent(void *arg, struct tcp_pcb *pcb, u16_t length)
{
    (void)pcb;
    (void)length;
    push(arg);
    return ERR_OK;
}

static err_t on_poll(void *arg, struct tcp_pcb *pcb)
{
    if (pcb->state == ESTABLISHED) {
        push(arg);
    }
    return ERR_OK;
}

/* The connection is gone already. */
static void on_error(void *arg, err_t error)
{
    struct connection *c = arg;

    (void)error;
    c->pcb = NULL;
    give_answer(c->service, c->number, AGENTIC_TOOL_FAILED, NULL, 0);
}

/* True if these bytes complete a message. */
static bool take(struct connection *c, const struct pbuf *packet)
{
    for (const struct pbuf *p = packet; p != NULL; p = p->next) {
        for (uint32_t i = 0; i < p->len; i++) {
            if (frame_take(&c->receiver, ((const uint8_t *)p->payload)[i])) {
                return true; /* the gateway has nothing to add */
            }
        }
    }
    return false;
}

static err_t on_received(void *arg, struct tcp_pcb *pcb, struct pbuf *packet, err_t error)
{
    struct connection *c = arg;

    (void)error; /* always ERR_OK */
    if (packet == NULL) {
        return fail(c); /* closed without an answer */
    }
    const bool complete = take(c, packet);
    tcp_recved(pcb, packet->tot_len);
    pbuf_free(packet);
    if (complete && frame_service(&c->receiver) == c->service
        && frame_number(&c->receiver) == c->number) {
        return succeed(c);
    }
    return complete || c->receiver.broken ? fail(c) : ERR_OK;
}

void stack_start(stack_answer_t answer)
{
    ip4_addr_t address, mask, gateway;

    give_answer = answer;
    lwip_init();
    /* The addresses are constants, so this cannot fail. */
    (void)ip4addr_aton(STACK_ADDRESS, &address);
    (void)ip4addr_aton(STACK_GATEWAY, &gateway);
    IP4_ADDR(&mask, 255, 255, 255, 0);
    /* This fails only if there is no memory, and then no request finds a route. */
    if (netif_add(&line, &address, &mask, &gateway, NULL, slipif_init, ip4_input) != NULL) {
        netif_set_default(&line);
        netif_set_link_up(&line);
        netif_set_up(&line);
    }
}

void stack_send(uint32_t service, uint32_t number, const uint8_t *data, uint32_t length)
{
    struct connection *c = &connections[service];

    if (c->pcb != NULL) {
        (void)drop(c); /* its server has given up on it */
    }
    c->service = service;
    c->number = number;
    c->length = FRAME_HEADER + length;
    c->written = 0;
    c->receiver.received = 0;
    c->receiver.broken = false;
    frame_header(c->request, (uint8_t)service, number, length);
    for (uint32_t i = 0; i < length; i++) {
        c->request[FRAME_HEADER + i] = data[i];
    }
    c->pcb = tcp_new();
    if (c->pcb == NULL) {
        give_answer(service, number, AGENTIC_TOOL_FAILED, NULL, 0);
        return;
    }
    tcp_arg(c->pcb, c);
    tcp_recv(c->pcb, on_received);
    tcp_sent(c->pcb, on_sent);
    tcp_err(c->pcb, on_error);
    tcp_poll(c->pcb, on_poll, POLL_INTERVAL);
    if (tcp_connect(c->pcb, netif_ip_gw4(&line), (u16_t)(STACK_FIRST_PORT + service), on_connected)
        != ERR_OK) {
        (void)fail(c); /* not in a callback */
    }
}

void stack_receive(void)
{
    slipif_poll(&line);
}

/* In steps, because lwIP runs a timer that is overdue only once. */
void stack_tick(void)
{
    for (uint32_t i = 0; i < TICKS_PER_SECOND; i++) {
        now += TICK;
        sys_check_timeouts();
    }
}

void stack_stop(void)
{
    for (uint32_t s = 0; s < AGENTIC_LINK_SERVICES; s++) {
        if (connections[s].pcb != NULL) {
            (void)fail(&connections[s]); /* not in a callback */
        }
    }
}

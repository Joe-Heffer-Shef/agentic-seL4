/*
 * network: owns the device through which every external service is reached. For now
 * that is a serial port, which carries IP packets (SLIP, RFC 1055) to a gateway outside the
 * system. The driver (agentic/uart.h) uses no direct memory access, so this domain can reach
 * no memory but its own. An Ethernet driver could, on a kernel without an IOMMU
 * (docs/proposals/networking.md).
 *
 * Its clients are the networked tools, never the agent. Each has a link of its own
 * (agentic/link.h), which decides the service that a request goes to. llm-inference encrypts
 * what it sends, so this domain only passes its bytes on (relay.h). It still sees everything that
 * web-fetch and email send. The monitor lets only domains whose taint an external service
 * admits use those tools, so that is all it can disclose.
 */

#include <stdbool.h>
#include <stdio.h>

#include <lwip/sio.h>
#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/stream.h>
#include <agentic/system.h>
#include <agentic/uart.h>

#include "relay.h"
#include "stack.h"

#define NETWORK_UART UART_HANDLE(NETWORK_SLOT_UART)

static uint32_t taken[AGENTIC_LINK_SERVICES]; /* last request seen */

/* The port stopped taking bytes. For good, because part of a packet may be on the line. */
static bool stuck;
static bool closed; /* and the requests that were waiting have failed */

/* A byte takes 87 microseconds at 115200 baud, and looking this often takes far longer. This
 * domain has a higher priority than the agent, so it must not look for ever. */
#define LOOKS 1000000u

/* The four functions with which lwIP reaches a serial line. There is one line. */
sio_fd_t sio_open(u8_t number)
{
    (void)number;
    return &stuck; /* anything but NULL */
}

void sio_send(u8_t byte, sio_fd_t port)
{
    (void)port;
    for (uint32_t looks = 0; !stuck && !uart_can_send(NETWORK_UART); looks++) {
        stuck = looks == LOOKS;
    }
    if (!stuck) {
        uart_send(NETWORK_UART, byte);
    }
}

u32_t sio_tryread(sio_fd_t port, u8_t *data, u32_t length)
{
    u32_t count = 0;

    (void)port;
    while (count < length && uart_received(NETWORK_UART)) {
        data[count++] = uart_take(NETWORK_UART);
    }
    return count;
}

static struct agentic_link_page *page(seL4_Word service, int answer)
{
    return (struct agentic_link_page *)NETWORK_LINK_VADDR(service) + answer;
}

static void answer(uint32_t service, uint32_t number, uint32_t status, const uint8_t *data,
                   uint32_t length)
{
    struct agentic_link_page *to = page(service, 1);

    to->number = 0;
    for (uint32_t i = 0; i < length; i++) {
        to->data[i] = data[i];
    }
    to->status = status;
    to->length = length;
    to->number = number;
    seL4_Signal(NETWORK_SLOT_WAKE(service));
}

static void close_if_stuck(void)
{
    if (stuck && !closed) {
        printf("network: the port takes no more bytes, closing the line\n");
        uart_stop_interrupts(NETWORK_UART);
        closed = true;
        relay_stop();
        stack_stop();
    }
}

/* Copy the request first, then check that it was not withdrawn or replaced meanwhile. */
static void take_request(uint32_t service)
{
    static uint8_t copy[AGENTIC_LINK_DATA];
    const struct agentic_link_page *from = page(service, 0);
    uint32_t number = from->number;
    uint32_t length = from->length;

    if (number == 0 || number == taken[service] || length > AGENTIC_LINK_DATA) {
        return;
    }
    for (uint32_t i = 0; i < length; i++) {
        copy[i] = from->data[i];
    }
    if (from->number != number) {
        return; /* the server has signalled again, or withdrew it */
    }
    taken[service] = number;
    if (closed) {
        answer(service, number, AGENTIC_TOOL_FAILED, NULL, 0);
        return;
    }
    stack_send(service, number, copy, length);
}

static void wake_inference(void)
{
    seL4_Signal(NETWORK_SLOT_WAKE(AGENTIC_LINK_INFERENCE));
}

/* A signal from a tool server. */
static void look_at(uint32_t service)
{
    if (service == AGENTIC_LINK_INFERENCE) {
        relay_look();
    } else {
        take_request(service);
    }
}

int main(void)
{
    uart_init(NETWORK_UART, true);
    stack_start(answer);
    relay_start((struct agentic_stream_page *)page(AGENTIC_LINK_INFERENCE, 1),
                (const struct agentic_stream_page *)page(AGENTIC_LINK_INFERENCE, 0),
                wake_inference);
    /* An acknowledgement that fails stops further interrupts. The callers then wait
     * until their time is up. */
    (void)seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ);
    for (;;) {
        seL4_Word events;
        seL4_Wait(NETWORK_SLOT_EVENTS, &events);
        if ((events & NETWORK_EVENT_IRQ) != 0 && !closed) {
            /* The interrupt is edge triggered on pc99. Allow the next one before emptying
             * the port, so that a byte which arrives in between is not missed. On bcm2711
             * it is level triggered, and this order only wakes the domain once more. */
            (void)seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ); /* as above */
            stack_receive();
        }
        if ((events & NETWORK_EVENT_CLOCK) != 0 && !closed) {
            stack_tick();
        }
        for (uint32_t s = 0; s < AGENTIC_LINK_SERVICES; s++) {
            if ((events & NETWORK_EVENT_LINK(s)) != 0) {
                look_at(s);
            }
        }
        close_if_stuck();
    }
}

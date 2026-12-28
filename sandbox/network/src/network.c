/*
 * network: owns the device through which every external service is reached. For now
 * that is a serial port, which carries IP packets (SLIP, RFC 1055) to a gateway outside the
 * system. The driver (agentic/uart.h) uses no direct memory access, so this domain can reach
 * no memory but its own. An Ethernet driver could, on a kernel without an IOMMU
 * (docs/proposals/networking.md).
 *
 * Its clients are the networked tools, never the agent. Each has a link of its own
 * (agentic/link.h) and a connection of its own to a server outside. They encrypt what they send,
 * so this domain only passes their bytes on (relay.h). It can disclose which servers they reach,
 * when, and how much they send.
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

/* The port stopped taking bytes. For good, because part of a packet may be on the line. */
static bool stuck;
static bool closed; /* and with it every connection */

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

static struct agentic_stream_page *page(uint32_t service, uint32_t answer)
{
    return (struct agentic_stream_page *)NETWORK_LINK_VADDR(service) + answer;
}

static void wake_server(uint32_t service)
{
    seL4_Signal(NETWORK_SLOT_WAKE(service));
}

static void close_if_stuck(void)
{
    if (stuck && !closed) {
        printf("network: the port takes no more bytes, closing the line\n");
        uart_stop_interrupts(NETWORK_UART);
        closed = true;
        relay_stop();
    }
}

int main(void)
{
    uart_init(NETWORK_UART, true);
    stack_start();
    for (uint32_t s = 0; s < AGENTIC_LINK_SERVICES; s++) {
        relay_start(s, page(s, 1), page(s, 0), wake_server);
    }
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
                relay_look(s);
            }
        }
        close_if_stuck();
    }
}

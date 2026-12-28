/*
 * clock: signals each networked tool once a second, so that a tool can stop waiting for an
 * outside service (sandbox/network/src/remote.c). It signals the network domain too, which
 * needs to know when to send a lost packet again. It is a domain of its own because the
 * network domain handles bytes from outside the system. If that domain stops or is taken
 * over, the tools still get their signals. Nothing sends this domain anything.
 *
 * It is not trusted for containment. If it stops, requests have no time limit. If it
 * signals too often, they fail early.
 */

#include <stdbool.h>

#include <sel4/sel4.h>

#include <agentic/clock.h>
#include <agentic/link.h>
#include <agentic/system.h>

int main(void)
{
    const seL4_Word clock = CLOCK_HANDLE(CLOCK_SLOT_PORTS);

    clock_init(clock);
    for (;;) {
#ifndef CLOCK_POLLED
        /* The interrupt is edge triggered, so allow the next one before the device can raise
         * it. An acknowledgement that fails stops the clock. */
        (void)seL4_IRQHandler_Ack(CLOCK_SLOT_IRQ);
#endif
        bool passed = clock_passed(clock);
        for (seL4_Word s = 0; passed && s < AGENTIC_LINK_SERVICES; s++) {
            seL4_Signal(CLOCK_SLOT_TICK(s));
        }
        if (passed) {
            seL4_Signal(CLOCK_SLOT_TICK_NETWORK);
        }
#ifndef CLOCK_POLLED
        seL4_Wait(CLOCK_SLOT_EVENTS, NULL);
#endif
    }
}

/* See stack.h. */

#include <stddef.h>
#include <stdint.h>

#include <lwip/dns.h>
#include <lwip/init.h>
#include <lwip/ip4.h>
#include <lwip/netif.h>
#include <lwip/sys.h>
#include <lwip/timeouts.h>
#include <netif/slipif.h>

#include "stack.h"

#define TICK 250u /* milliseconds: how often TCP looks at its timers */
#define TICKS_PER_SECOND 4u

static struct netif line;
static uint32_t now; /* milliseconds, from the clock domain's signals */

u32_t sys_now(void)
{
    return now;
}

void stack_start(void)
{
    ip4_addr_t address, mask, gateway;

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
    dns_setserver(0, &gateway);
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

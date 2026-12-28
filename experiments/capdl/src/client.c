/* Plays an agent: calls the monitor, and after each reply uses what it was given. */

#include <sel4/sel4.h>

#include "layout.h"

static void ask_monitor(void)
{
    (void)seL4_Call(CLIENT_CONTROL, seL4_MessageInfo_new(0, 0, 0, 0));
}

int main(void)
{
    volatile seL4_Word *status = (seL4_Word *)STATUS_VADDR;
    volatile seL4_Word *buffer = (seL4_Word *)BUFFER_VADDR;

    status[0] = 1;
    ask_monitor(); /* maps the buffer and gives out the tool */
    status[1] = buffer[0];
    buffer[1] = 0xc11e;
    (void)seL4_Call(CLIENT_TOOL, seL4_MessageInfo_new(0, 0, 0, 0));
    ask_monitor();         /* takes both away */
    status[2] = buffer[0]; /* faults */
    status[3] = 1;
    ask_monitor();
    return 0;
}

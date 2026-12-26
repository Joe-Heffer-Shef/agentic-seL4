/*
 * Ends the root task on a 1 MB boundary of physical memory, by adding to its .bss.
 *
 * The verified kernel lists only the first 50 regions of memory for the root task, and the
 * rest is lost. On bcm2711, 44 of them are devices and scraps of the kernel. Free memory
 * comes next, from the end of the root task up, in blocks that are each as large as the
 * alignment of their address. From a 1 MB boundary the six blocks add up to 123 MB or
 * more. From any page boundary they can add up to less than 1 MB.
 *
 * The boot loader puts the root task after the kernel and its device tree, 0x42000 above
 * the addresses that it is linked at. If that is no longer right, agentic_load_init can
 * find too little memory and stop.
 */
SECTIONS
{
    .padding (NOLOAD) :
    {
        . = ALIGN(0x100000) - 0x42000 + (ABSOLUTE(.) % 0x100000 > 0xbe000 ? 0x100000 : 0);
    }
}
INSERT AFTER .bss;

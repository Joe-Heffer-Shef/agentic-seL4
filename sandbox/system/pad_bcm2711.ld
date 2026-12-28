/*
 * Ends the root task on a 4 MB boundary of physical memory, by adding to its .bss.
 *
 * The verified kernel lists only the first 50 regions of memory for the root task, and the
 * rest is lost. On bcm2711 with 1 GB, 45 of them are devices and scraps of the kernel. Free
 * memory comes next, from the end of the root task up, in blocks that are each as large as
 * the alignment of their address. From a 4 MB boundary the five blocks add up to 124 MB or
 * more. From a 1 MB boundary they can add up to 31 MB, and from a page boundary to less
 * than 1 MB.
 *
 * The boot loader puts the root task after the kernel and its device tree, 0x42000 above
 * the addresses that it is linked at. If that is no longer right, agentic_load_init can
 * find too little memory and stop.
 */
SECTIONS
{
    .padding (NOLOAD) :
    {
        . = ALIGN(0x400000) - 0x42000 + (ABSOLUTE(.) % 0x400000 > 0x3be000 ? 0x400000 : 0);
    }
}
INSERT AFTER .bss;

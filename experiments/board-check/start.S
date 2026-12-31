/*
 * Start of the board check. The firmware starts it at EL2 with the caches off, on one core.
 * It can run at any address.
 */

.section .text.start, "ax"
.global _start
_start:
    adr     x0, stack_top
    mov     sp, x0
    adr     x0, vectors
    msr     vbar_el2, x0
    adr     x0, bss_start
    adr     x1, bss_end
1:  cmp     x0, x1
    b.hs    2f
    str     xzr, [x0], #8
    b       1b
2:  bl      main
3:  wfe
    b       3b

/* Every exception ends the run with a report. */
.balign 2048
vectors:
.rept 16
    mrs     x0, esr_el2
    mrs     x1, elr_el2
    mrs     x2, far_el2
    b       exception
    .balign 128
.endr

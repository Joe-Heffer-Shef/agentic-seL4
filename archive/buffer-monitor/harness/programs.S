/* The protection domains' programs, embedded in the root task's image. */

    .section .rodata
    .balign 16
    .global supervisor_elf
supervisor_elf:
    .incbin SUPERVISOR_ELF
    .balign 16
    .global tenant_elf
tenant_elf:
    .incbin TENANT_ELF

    .section .note.GNU-stack, "", @progbits

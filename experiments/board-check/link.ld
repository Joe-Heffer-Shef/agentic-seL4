SECTIONS
{
    . = 0;
    .text : { *(.text.start) *(.text*) }
    .rodata : { *(.rodata*) }
    .data : { *(.data*) }
    .bss ALIGN(16) (NOLOAD) :
    {
        bss_start = .;
        *(.bss*) *(COMMON)
        . = ALIGN(16);
        bss_end = .;
        . += 0x4000;
        stack_top = .;
    }
    /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) }
}

/*
 * What the monitor uses of seL4's util_libs and sel4utils, for host tests. A fatal log ends the
 * program there, and fake_kernel.c decides what it does here.
 */

#ifndef UTIL_H
#define UTIL_H

#include <stdbool.h>

#include <sel4/sel4.h>

#define BIT(n) (1ul << (n))
#define ZF_LOGF_IF(condition, ...)     \
    do {                               \
        if (condition) {               \
            kernel_fatal(__VA_ARGS__); \
        }                              \
    } while (0)
#define ZF_LOGF_IFERR(error, ...) ZF_LOGF_IF((error) != 0, __VA_ARGS__)
#define printf kernel_print /* keeps start.c's messages out of the test's output */

void kernel_fatal(const char *format, ...);
int kernel_print(const char *format, ...);

/* From sel4utils/util.h. */
static inline seL4_Word sel4utils_get_instruction_pointer(seL4_UserContext regs)
{
    return regs.rip;
}

#endif /* UTIL_H */

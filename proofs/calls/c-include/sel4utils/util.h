/* What start.c uses of seL4's sel4utils, for AutoCorres2 verification only. */
#ifndef AGENTIC_VERIFY_SEL4UTILS_H
#define AGENTIC_VERIFY_SEL4UTILS_H

#include <sel4/sel4.h>

static inline seL4_Word sel4utils_get_instruction_pointer(seL4_UserContext regs)
{
    return regs.rip;
}

#endif /* AGENTIC_VERIFY_SEL4UTILS_H */

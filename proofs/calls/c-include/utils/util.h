/* What platform_sel4.c and start.c use of seL4's util_libs, for AutoCorres2 verification only.
 * On seL4 a fatal log ends the program. Here it goes on, so the proofs also cover
 * what the code after it would do. */
#ifndef AGENTIC_VERIFY_UTIL_H
#define AGENTIC_VERIFY_UTIL_H

/* The proofs are about the Arm version, as the kernel that they assume is (arch.h). */
#define CONFIG_ARCH_ARM 1

#define BIT(n) (1ul << (n))
#define ZF_LOGF_IF(condition, ...) \
    do {                           \
        if (condition) {           \
        }                          \
    } while (0)
#define ZF_LOGF_IFERR(error, ...) ZF_LOGF_IF((error) != 0, __VA_ARGS__)

#endif /* AGENTIC_VERIFY_UTIL_H */

/* What start.c uses of stdio.h, for AutoCorres2 verification only. The parser does not accept
 * functions like printf. Printing makes no kernel call that a verified kernel allows. */
#ifndef AGENTIC_VERIFY_STDIO_H
#define AGENTIC_VERIFY_STDIO_H

#define printf(...) \
    do {            \
    } while (0)

#endif /* AGENTIC_VERIFY_STDIO_H */

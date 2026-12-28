/* Minimal stddef.h shim for AutoCorres2 verification only. */
#ifndef AGENTIC_VERIFY_STDDEF_H
#define AGENTIC_VERIFY_STDDEF_H

typedef unsigned long size_t;

#define NULL ((void *)0)

/* tool.h leaves this type open, which the parser does not accept. The monitor never uses it. */
struct agentic_link_page {
    char unused;
};

#endif /* AGENTIC_VERIFY_STDDEF_H */

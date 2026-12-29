/* Minimal stddef.h shim for AutoCorres2 verification only. */
#ifndef AGENTIC_VERIFY_STDDEF_H
#define AGENTIC_VERIFY_STDDEF_H

typedef unsigned long size_t;

#define NULL ((void *)0)

/* tool.h leaves this type open, which the parser does not accept. The monitor never uses it. */
struct agentic_link_page {
    char unused;
};

/* The parser does not read strings. tool.h has this for the name of a tool, which no code uses here. */
#define AGENTIC_TOOL_NAME(text) ((const char *)0)

/* Which functions a pointer in struct agentic_tool can stand for: see any_tool.c. */
#define AGENTIC_TOOL_CALLS(function) __attribute__((calls(any_##function)))

#endif /* AGENTIC_VERIFY_STDDEF_H */

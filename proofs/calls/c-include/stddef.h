/* Minimal stddef.h shim for AutoCorres2 verification only. */
#ifndef AGENTIC_VERIFY_STDDEF_H
#define AGENTIC_VERIFY_STDDEF_H

typedef unsigned long size_t;

/* The parser does not read assertions, which the compiler checks. */
#define _Static_assert(condition, text) struct agentic_link_page

#define NULL ((void *)0)

/* tool.h leaves this type open, which the parser does not accept. link.h defines it, and includes
 * tool.h. The files that do not include link.h never use it. */
#ifndef AGENTIC_LINK_H
struct agentic_link_page {
    char unused;
};
#endif

/* The parser does not read strings. tool.h has this for the name of a tool, which no code uses here. */
#define AGENTIC_TOOL_NAME(text) ((const char *)0)

/* Which functions a pointer in struct agentic_tool can stand for: see any_tool.c. */
#define AGENTIC_TOOL_CALLS(function) __attribute__((calls(any_##function)))

#endif /* AGENTIC_VERIFY_STDDEF_H */

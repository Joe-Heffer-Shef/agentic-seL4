/*
 * The interpreter of code-exec. It is a file of its own because the C parser of the proofs in
 * proofs/calls/ does not take it. They cover the rest of the tool.
 */

#ifndef INTERPRETER_H
#define INTERPRETER_H

#include <stddef.h>
#include <stdint.h>

#include <agentic/tool.h>

/* Run a program, and write its result to the client's buffer. */
struct agentic_tool_reply interpreter_run(uint64_t badge, const uint8_t *code, size_t len);

#endif /* INTERPRETER_H */

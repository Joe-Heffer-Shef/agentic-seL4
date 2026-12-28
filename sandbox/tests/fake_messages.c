/*
 * Runs serve.c on the host, with a core that only records what it is asked (test_serve.py).
 * Reads requests from the standard input until it ends, and writes one record for each.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <agentic/serve.h>

#define CONTROL 5u

struct request {
    seL4_Word label;
    seL4_Word length;
    seL4_Word registers[8];
};

/* What the core was asked, and what the supervisor got back. */
struct answer {
    uint64_t op, count, args[4];
    seL4_Word info, registers[2];
};

static struct request request;
static struct answer answer;

struct agentic_reply agentic_dispatch(struct agentic_monitor *m, uint64_t op, const uint64_t *args,
                                      uint32_t count)
{
    (void)m;
    answer.op = op;
    answer.count = count;
    memcpy(answer.args, args, sizeof answer.args);
    return (struct agentic_reply){AGENTIC_NO_SPACE, op + 1000u};
}

seL4_Word seL4_GetMR(int i)
{
    return request.registers[i];
}

void seL4_SetMR(int i, seL4_Word mr)
{
    answer.registers[i] = mr;
}

seL4_MessageInfo_t seL4_Recv(seL4_CPtr src, seL4_Word *sender)
{
    (void)sender;
    if (src != CONTROL) {
        exit(EXIT_FAILURE);
    }
    if (fread(&request, sizeof request, 1, stdin) != 1) {
        exit(EXIT_SUCCESS); /* agentic_serve never returns */
    }
    memset(&answer, 0, sizeof answer);
    return seL4_MessageInfo_new(request.label, 0, 0, request.length);
}

seL4_MessageInfo_t seL4_ReplyRecv(seL4_CPtr src, seL4_MessageInfo_t info, seL4_Word *sender)
{
    answer.info = info.words[0];
    if (fwrite(&answer, sizeof answer, 1, stdout) != 1) {
        exit(EXIT_FAILURE);
    }
    return seL4_Recv(src, sender);
}

int main(void)
{
    agentic_serve(NULL, CONTROL);
}

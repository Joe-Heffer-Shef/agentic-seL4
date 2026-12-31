/*
 * Entry point shared by every tool server: one message at a time.
 *
 * On a kernel without MCS, a server that answers a call later has to save the
 * reply capability in a CNode. It gets a CNode of its own for that, separate from
 * its CSpace's root, with one slot for each client. The kernel does not copy reply
 * capabilities, and no other capability can get in: nobody has the grant right to
 * send one, and the server cannot name its endpoint as a source to copy from.
 *
 * Arguments: the endpoint, the first address of the reply CNode, and the address
 * of the mailbox. Slot 0 of that CNode, which no client uses, holds the capability
 * to the CNode itself. Three more are optional: the address and number of the
 * buffers shared with clients, and the address of the page for outbound data. Two more
 * are for a link to the network domain: the address of its pages, and the capability
 * that wakes the domain. Then come the limit on a request over that link, in
 * seconds, and the address of the list of what clients may reach. The last is the address of
 * the pages that only this server can read. Each is 0 if there is none.
 */

#include <stdio.h>
#include <stdlib.h>

#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/tool.h>

static seL4_CPtr network;

static void wake_network(void)
{
    seL4_Signal(network);
}

static seL4_MessageInfo_t set_message(struct agentic_tool_reply r)
{
    seL4_SetMR(0, r.status);
    seL4_SetMR(1, r.length);
    seL4_SetMR(2, r.label);
    seL4_SetMR(3, r.value);
    return seL4_MessageInfo_new(0, 0, 0, 4);
}

/* Do what the monitor asks, and say so in the mailbox. If the monitor gave up on
 * an earlier message and wrote a new one while this read it, read it again. */
static void answer_monitor(struct agentic_tool_mailbox *box, seL4_CPtr replies)
{
    uint64_t number, steps, badge;
    bool ok;

    do {
        number = box->number;
        steps = box->steps;
        badge = box->badge;
    } while (number != box->number);
    ok = agentic_tool_clean_up(&agentic_this_tool, steps, badge);
    if (ok && (steps & AGENTIC_TOOL_ABORT) != 0) {
        ok = seL4_CNode_Delete(replies, badge, AGENTIC_TOOL_CLIENT_BITS) == seL4_NoError;
    }
    box->ok = ok;
    box->answered = number;
}

/* Send the calls that were held until now. If a caller was suspended since, the kernel
 * has removed the reply capability and this has no effect. */
static void send_answers(seL4_CPtr replies)
{
    uint64_t client;
    struct agentic_tool_reply answer;

    while (agentic_tool_next_answer(&client, &answer)) {
        seL4_Send(replies + client, set_message(answer));
    }
}

/* The boot arguments, in the order that the comment above gives. */
enum {
    ARG_ENDPOINT,
    ARG_REPLIES,
    ARG_MAILBOX,
    ARG_REQUIRED,
    ARG_BUFFERS = ARG_REQUIRED,
    ARG_BUFFER_COUNT,
    ARG_SINK,
    ARG_LINK,
    ARG_NETWORK,
    ARG_SECONDS,
    ARG_ALLOWED,
    ARG_PRIVATE
};

/* An argument that the loader did not give is 0. */
static seL4_Word argument(int argc, char **argv, int index)
{
    return index < argc ? strtoul(argv[index], NULL, 10) : 0;
}

/* Connect the pages of a link to the network domain, if the tool has one. */
static void set_link(uintptr_t pages, seL4_CPtr wake, uint64_t seconds, const char *allowed)
{
    if (pages == 0 || wake == 0) {
        return;
    }
    network = wake;
    struct agentic_tool_link link = {
        (struct agentic_link_page *)pages,
        (const struct agentic_link_page *)(pages + sizeof(struct agentic_link_page)), wake_network,
        seconds, allowed};
    agentic_tool_set_link(link);
}

/* Keep the caller's reply capability, to answer later. A repeated call replaces the
 * one of the first. If saving fails the client waits until it is suspended or
 * revoked. */
static void hold_caller(seL4_CPtr replies, seL4_Word badge)
{
    if (seL4_CNode_Delete(replies, badge, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError
        || seL4_CNode_SaveCaller(replies, badge, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError) {
        printf("%s: cannot hold a call\n", agentic_this_tool.name);
    }
}

/* Carry out a client's request, and send the answers to earlier calls that are due. */
static struct agentic_tool_reply serve_client(seL4_MessageInfo_t info, seL4_Word badge,
                                              seL4_CPtr replies)
{
    seL4_Word length = seL4_MessageInfo_get_length(info);
    seL4_Word op = seL4_MessageInfo_get_label(info);
    uint64_t arg = length > 0 ? seL4_GetMR(0) : 0;
    uint64_t number = length > 1 ? seL4_GetMR(1) : 0;
    struct agentic_tool_reply reply =
        agentic_tool_dispatch(&agentic_this_tool, badge, op, arg, number);

    send_answers(replies);
    return reply;
}

/* The monitor comes first, so that a call it aborts is not answered. An answer comes before
 * the clock, so that one which arrives with the last tick still counts. */
static void take_signals(seL4_Word badge, struct agentic_tool_mailbox *box, seL4_CPtr replies)
{
    if ((badge & AGENTIC_TOOL_MONITOR_BADGE) != 0) {
        answer_monitor(box, replies);
    }
    if ((badge & AGENTIC_TOOL_LINK_BADGE) != 0 && agentic_this_tool.wake != NULL) {
        AGENTIC_TOOL_CALLS(wake) agentic_this_tool.wake();
    }
    if ((badge & AGENTIC_TOOL_CLOCK_BADGE) != 0 && agentic_this_tool.tick != NULL) {
        AGENTIC_TOOL_CALLS(tick) agentic_this_tool.tick();
    }
    send_answers(replies);
}

/* What this file does not need itself. */
static void set_up_tool(int argc, char **argv)
{
    void *buffers = (void *)argument(argc, argv, ARG_BUFFERS);
    const seL4_Word buffer_count = argument(argc, argv, ARG_BUFFER_COUNT);
    void *sink = (void *)argument(argc, argv, ARG_SINK);
    const void *private_pages = (const void *)argument(argc, argv, ARG_PRIVATE);
    const seL4_Word link = argument(argc, argv, ARG_LINK);
    const seL4_CPtr wake = argument(argc, argv, ARG_NETWORK);
    const seL4_Word seconds = argument(argc, argv, ARG_SECONDS);
    const char *allowed = (const char *)argument(argc, argv, ARG_ALLOWED);

    agentic_tool_set_buffers(buffers, buffer_count);
    agentic_tool_set_sink(sink);
    agentic_tool_set_private(private_pages);
    set_link(link, wake, seconds, allowed);
}

/* Do what one message asks, and wait for the next. */
static seL4_MessageInfo_t serve_one(seL4_CPtr endpoint, seL4_CPtr replies,
                                    struct agentic_tool_mailbox *box, seL4_MessageInfo_t info,
                                    seL4_Word *badge)
{
    const seL4_Word from = *badge;

    /* A notification. The kernel delivers it before any request that is queued, and
     * nobody waits for a reply to it. */
    if (from >= AGENTIC_TOOL_CLIENTS) {
        take_signals(from, box, replies);
        return seL4_Recv(endpoint, badge);
    }
    struct agentic_tool_reply reply = serve_client(info, from, replies);
    if (reply.status == AGENTIC_TOOL_HELD) {
        hold_caller(replies, from);
        return seL4_Recv(endpoint, badge);
    }
    return seL4_ReplyRecv(endpoint, set_message(reply), badge);
}

int main(int argc, char **argv)
{
    if (argc < ARG_REQUIRED) {
        printf("%s: arguments missing\n", agentic_this_tool.name);
        return 1;
    }
    const seL4_CPtr endpoint = argument(argc, argv, ARG_ENDPOINT);
    const seL4_CPtr replies = argument(argc, argv, ARG_REPLIES);
    struct agentic_tool_mailbox *box =
        (struct agentic_tool_mailbox *)argument(argc, argv, ARG_MAILBOX);
    set_up_tool(argc, argv);

    seL4_Word badge;
    seL4_MessageInfo_t info = seL4_Recv(endpoint, &badge);
    for (;;) {
        info = serve_one(endpoint, replies, box, info, &badge);
    }
}

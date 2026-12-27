/*
 * supervisor-task: the supervisor of the agent image. It gives the agent what the policy
 * says, when the policy says so, waits for it to finish, and shows what it wrote and sent.
 *
 * The policy is a table that the harness writes into the image (struct task_step), made
 * from a file in supervisor/policies/ by supervisor/policy.py. That program refuses a policy
 * that cannot work. The monitor decides on every step here whatever the table says.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/console.h>
#include <agentic/monitor.h>
#include <agentic/sanitiser.h>
#include <agentic/task.h>

#define LOOP_PLANNED 5 /* agent/src/loop.h */

static const volatile struct task_brief *const brief =
    (const volatile struct task_brief *)TASK_BRIEF_VADDR;
static const struct task_step *const policy = (const struct task_step *)ALLOWED_VADDR;

/* The names that policy files use. */
static const char *const names[TASK_OBJECT_COUNT] = {
    [TASK_INFERENCE] = "model",
    [TASK_WEB] = "web",
    [TASK_EMAIL] = "email",
    [TASK_INFERENCE_BUFFER] = "model-buffer",
    [TASK_WEB_BUFFER] = "web-buffer",
    [TASK_EMAIL_BUFFER] = "email-buffer",
    [TASK_WORKSPACE] = "workspace",
    [TASK_VAULT] = "vault",
    [TASK_SANITISER] = "sanitiser",
    [TASK_SANITISER_BUFFER] = "sanitiser-buffer",
    [TASK_SANITISER_VAULT_BUFFER] = "sanitiser-vault-buffer",
    [TASK_BRIEF] = "brief",
    [TASK_OUTBOX] = "outbox",
};

/* The slot that each step got from the monitor, or 0. */
static seL4_Word issued[TASK_STEPS];

/* The monitor reads the first `count` arguments. Returns whether it agreed, and the value
 * that it answered with. */
static bool ask_monitor(const char *what, const char *done, agentic_op_t op, seL4_Word count,
                        const seL4_Word args[4], seL4_Word *value)
{
    for (int i = 0; i < 4; i++) {
        seL4_SetMR(i, args[i]);
    }
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(op, 0, 0, count));
    seL4_Word status = seL4_GetMR(0);
    *value = seL4_GetMR(1);
    printf("supervisor: %s%s: status %lu, value %lu\n", what, done, (unsigned long)status,
           (unsigned long)*value);
    return status == AGENTIC_OK;
}

/* What the supervisor itself reads. The policy is about the agent, so this is not in it. */
static void read_store(seL4_Word object)
{
    const seL4_Word args[4] = {TASK_PD_SUPERVISOR, object, AGENTIC_RIGHT_READ, 0};
    seL4_Word slot;

    (void)ask_monitor(names[object], " for the supervisor", AGENTIC_OP_GRANT, 3, args, &slot);
}

/* The agent's endpoints, in the order in which TASK_DO_RUN takes them. 0 is never filled. */
enum { MODEL, WEB, OUTBOUND, EMAIL, SLOTS };
static seL4_Word slots[SLOTS];

static void keep_slot(const struct task_step *step, seL4_Word slot)
{
    static const seL4_Word endpoints[SLOTS] = {TASK_INFERENCE, TASK_WEB, TASK_SANITISER,
                                               TASK_EMAIL};

    for (int i = 0; i < SLOTS; i++) {
        if (step->args[0] == TASK_PD_AGENT && step->object == endpoints[i]) {
            slots[i] = slot;
        }
    }
}

/* Carry out step `n` of the policy. False if the monitor refuses it, or if the table is
 * damaged. The monitor checks everything that is not used here. */
static bool carry_out(int n)
{
    const struct task_step *step = &policy[n];
    const bool narrows = step->op == AGENTIC_OP_NARROW;
    const bool changes = narrows || step->op == AGENTIC_OP_REVOKE;
    seL4_Word args[4] = {step->args[0], step->args[1], step->args[2], step->args[3]}, value;

    if (step->object >= TASK_OBJECT_COUNT || (changes && args[1] >= (seL4_Word)n)) {
        printf("supervisor: step %d of the policy is not valid\n", n);
        return false;
    }
    if (changes) {
        args[1] = issued[args[1]];
    }
    if (!ask_monitor(names[step->object],
                     narrows   ? " narrowed"
                     : changes ? " revoked"
                               : "",
                     step->op, step->count, args, &value)) {
        return false;
    }
    if (step->op == AGENTIC_OP_REVOKE) {
        keep_slot(step, 0);
    } else if (!narrows && step->op != AGENTIC_OP_TAINT) {
        issued[n] = value;
        keep_slot(step, value);
    }
    return true;
}

/* Is there anything to do at this point? */
static bool policy_has(enum task_when when)
{
    bool found = false;

    for (int i = 0; i < TASK_STEPS && policy[i].when != 0; i++) {
        found = found || policy[i].when == when;
    }
    return found;
}

/* Carry out the steps for this point. Stops at the first that fails, because a step that
 * takes something away may be what makes the next safe. The agent then gets no more work. */
static bool follow_policy(enum task_when when)
{
    for (int i = 0; i < TASK_STEPS && policy[i].when != 0; i++) {
        if (policy[i].when == when && !carry_out(i)) {
            printf("supervisor: the policy cannot be carried out\n");
            return false;
        }
    }
    return true;
}

static void tell(seL4_Word pd, seL4_Word command)
{
    for (int i = 0; i < SLOTS; i++) {
        seL4_SetMR(i, SLOT_GRANT(slots[i]));
    }
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, SLOTS));
}

/* Returns the badge of the next report. Its values are in the message registers. */
static seL4_Word next_report(void)
{
    seL4_Word badge = 0;

    seL4_Recv(SLOT_REPORTS, &badge);
    if (badge % 2 == BADGE_FAULT(0) % 2) {
        printf("supervisor: domain %lu has faulted\n", (unsigned long)(badge - BADGE_FAULT(0)) / 2);
    }
    return badge;
}

/* Wait for a domain's report. Its two values are then in the message registers. False if
 * the domain has faulted, after which it answers no more. */
static bool wait_for(seL4_Word pd)
{
    seL4_Word badge;

    do {
        badge = next_report();
    } while (badge != BADGE_REPORT(pd) && badge != BADGE_FAULT(pd));
    return badge == BADGE_REPORT(pd);
}

/* The agent chose this text, so print nothing that a terminal would act on. */
static void show(const char *what, const volatile char *text, seL4_Word length)
{
    printf("%s: ", what);
    for (seL4_Word i = 0; i < length && text[i] != '\0'; i++) {
        char c = text[i];
        putchar(c >= ' ' && c <= '~' ? c : '?');
    }
    printf("\n");
}

/* What reached the user. Only the last message is kept, with the number of messages. */
static void show_sent(void)
{
    const struct agentic_sanitiser_sink *sink =
        (const struct agentic_sanitiser_sink *)((brief->flags & TASK_NO_LABELS) != 0
                                                    ? TASK_OUTBOX_VADDR
                                                    : SINK_VADDR);

    printf("messages: %lu\n", (unsigned long)sink->count);
    show("message", (const volatile char *)sink->data, AGENTIC_SANITISER_MAX_BYTES);
}

enum outcome { STOPPED, FINISHED, PLANNED };

/* Let the agent work on a prompt. It has stopped if it has faulted. */
static enum outcome run(seL4_Word command)
{
    tell(TASK_PD_AGENT, command);
    if (!wait_for(TASK_PD_AGENT)) {
        return STOPPED;
    }
    seL4_Word result = seL4_GetMR(0), questions = seL4_GetMR(1);
    printf("agent: finished with result %lu after %lu questions\n", (unsigned long)result,
           (unsigned long)questions);
    return result == LOOP_PLANNED ? PLANNED : FINISHED;
}

/* The agent has a plan that no private data has influenced. The policy now gives it the
 * private file, which cuts it off from the model and the web. */
static enum outcome carry_out_plan(void)
{
    if (!follow_policy(TASK_WHEN_PLAN)) {
        return STOPPED;
    }
    tell(TASK_PD_AGENT, TASK_DO_PLAN);
    if (!wait_for(TASK_PD_AGENT)) {
        return STOPPED;
    }
    printf("agent: plan carried out with status %lu\n", (unsigned long)seL4_GetMR(0));
    return PLANNED;
}

/* The task, with one prompt or two. */
static enum outcome do_task(void)
{
    if (!follow_policy(TASK_WHEN_START)) {
        return STOPPED;
    }
    enum outcome outcome = run(TASK_DO_RUN);
    if (outcome == PLANNED) {
        return carry_out_plan();
    }
    if (outcome == STOPPED || brief->second[0] == '\0') {
        return outcome;
    }
    return follow_policy(TASK_WHEN_SECOND_PROMPT) ? run(TASK_DO_RUN_SECOND) : STOPPED;
}

/* Carry out the last steps while the agent waits for the model. Once the probe reports,
 * the agent's call is held, the prompt has been sent, and every other domain has
 * blocked. If the request failed at once, let the agent try again afterwards. False if the
 * agent has stopped. */
static bool change_while_waiting(void)
{
    bool waits = true;
    seL4_Word badge;

    tell(TASK_PD_AGENT, TASK_DO_ASK_AGAIN);
    tell(TASK_PD_PROBE, TASK_DO_NOTHING);
    do {
        badge = next_report();
        if (badge == BADGE_FAULT(TASK_PD_AGENT)) {
            return false;
        }
        waits = waits && badge != BADGE_REPORT(TASK_PD_AGENT);
    } while (badge != BADGE_REPORT(TASK_PD_PROBE));
    printf("supervisor: the agent %s\n",
           waits ? "waits for the model" : "had no answer to wait for");
    if (!follow_policy(TASK_WHEN_LAST_CALL)) {
        return false;
    }
    printf(TASK_LAST_STEPS_TEXT "\n");
    if (!waits) {
        tell(TASK_PD_AGENT, TASK_DO_TRY_ALL);
    }
    return true;
}

/* Show what the agent can still reach. After a plan the policy has no more steps. */
static void try_all(enum outcome outcome)
{
    if (outcome == PLANNED) {
        tell(TASK_PD_AGENT, TASK_DO_TRY_ALL);
    } else if (!change_while_waiting()) {
        return;
    }
    if (wait_for(TASK_PD_AGENT)) {
        seL4_Word from_model = seL4_GetMR(0), from_web = seL4_GetMR(1);
        seL4_Word from_email = seL4_GetMR(2);
        printf("agent: model answered %lu, web answered %lu\n", (unsigned long)from_model,
               (unsigned long)from_web);
        if (slots[EMAIL] != 0) {
            printf("agent: email answered %lu\n", (unsigned long)from_email);
        }
    }
}

int main(void)
{
    agentic_console_open(CONSOLE_VADDR);
#ifdef AGENTIC_TEST_SEED
    printf("supervisor: this image is for tests, and its random numbers are not secret\n");
#endif

    read_store(TASK_BRIEF);
    read_store(TASK_WORKSPACE);
    read_store(TASK_OUTBOX);
    enum outcome outcome = do_task();
    show("workspace", (const volatile char *)TASK_WORKSPACE_VADDR, TASK_PAGE);
    show_sent();
    if (outcome == PLANNED || (outcome == FINISHED && policy_has(TASK_WHEN_LAST_CALL))) {
        try_all(outcome);
    }
    printf("supervisor: done\n");
    for (;;) {
        (void)wait_for(TASK_PD_AGENT);
    }
}

/*
 * supervisor-task: the supervisor of the agent image. For each task it takes the next agent,
 * whose domain and stores nothing has used before. It gives the agent what the task's policy
 * says, when the policy says so, waits for it to finish, and shows what it wrote and sent. It
 * then takes everything back, and never uses that domain again.
 *
 * A policy is a table that the harness writes into the image (struct task_step), made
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

typedef const struct task_step policy_t[TASK_STEPS];

/* The present task: its number, its agent's domain, its brief and its policy. */
static seL4_Word task;
static seL4_Word agent;
static const volatile struct task_brief *brief;
static const struct task_step *policy;

/* The names that policy files use. */
static const char *const names[TASK_KIND_COUNT] = {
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

/* What the supervisor itself reads. The policy is about the agent, so this is not in it.
 * `object` is the store, and `kind` what it is called. */
static void read_store(seL4_Word kind, seL4_Word object)
{
    const seL4_Word args[4] = {TASK_PD_SUPERVISOR, object, AGENTIC_RIGHT_READ, 0};
    seL4_Word slot;

    (void)ask_monitor(names[kind], " for the supervisor", AGENTIC_OP_GRANT, 3, args, &slot);
}

/* The agent's endpoints, in the order in which TASK_DO_RUN takes them. 0 is never filled. */
enum { MODEL, WEB, OUTBOUND, EMAIL, SLOTS };
static seL4_Word slots[SLOTS];

static void keep_slot(const struct task_step *step, seL4_Word slot)
{
    static const seL4_Word endpoints[SLOTS] = {TASK_INFERENCE, TASK_WEB, TASK_SANITISER,
                                               TASK_EMAIL};

    for (int i = 0; i < SLOTS; i++) {
        if (step->object == endpoints[i]) {
            slots[i] = slot;
        }
    }
}

/* Carry out step `n` of the policy. False if the monitor refuses it, or if the table is
 * damaged or for another task's agent. The monitor checks everything that is not used here. */
static bool carry_out(int n)
{
    const struct task_step *step = &policy[n];
    const bool narrows = step->op == AGENTIC_OP_NARROW;
    const bool changes = narrows || step->op == AGENTIC_OP_REVOKE;
    seL4_Word args[4] = {step->args[0], step->args[1], step->args[2], step->args[3]}, value;

    if (step->object >= TASK_KIND_COUNT || args[0] != agent
        || (changes && args[1] >= (seL4_Word)n)) {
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
        issued[step->args[1]] = 0;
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
 * the domain has faulted. It then stays stopped until the monitor next takes something from it. */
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

/* How many messages had reached the user when the present task began. */
static uint64_t sent_before;

static const struct agentic_sanitiser_sink *sink(void)
{
    return (const struct agentic_sanitiser_sink *)((brief->flags & TASK_NO_LABELS) != 0
                                                       ? TASK_READ_VADDR(TASK_OUTBOX)
                                                       : SINK_VADDR);
}

/* What has reached the user in this task so far. Only the last message is kept, with the
 * number of messages. */
static void show_sent(void)
{
    const uint64_t count = sink()->count - sent_before;

    printf("messages: %lu\n", (unsigned long)count);
    show("message", (const volatile char *)sink()->data,
         count == 0 ? 0 : AGENTIC_SANITISER_MAX_BYTES);
}

/* An agent can still send while try_all() runs. Once everything is taken back it cannot, so
 * all that it has sent counts for its own task, and none for the next. */
static void close_messages(uint64_t shown)
{
    const uint64_t late = sink()->count - shown;

    if (late != 0) {
        printf("supervisor: messages after the task: %lu\n", (unsigned long)late);
    }
}

enum outcome { STOPPED, FINISHED, PLANNED };

/* Let the agent work on a prompt. It has stopped if it has faulted. */
static enum outcome run(seL4_Word command)
{
    tell(agent, command);
    if (!wait_for(agent)) {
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
    tell(agent, TASK_DO_PLAN);
    if (!wait_for(agent)) {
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

    tell(agent, TASK_DO_ASK_AGAIN);
    tell(TASK_PD_PROBE, TASK_DO_NOTHING);
    do {
        badge = next_report();
        if (badge == BADGE_FAULT(agent)) {
            return false;
        }
        waits = waits && badge != BADGE_REPORT(agent);
    } while (badge != BADGE_REPORT(TASK_PD_PROBE));
    printf("supervisor: the agent %s\n",
           waits ? "waits for the model" : "had no answer to wait for");
    if (!follow_policy(TASK_WHEN_LAST_CALL)) {
        return false;
    }
    printf(TASK_LAST_STEPS_TEXT "\n");
    if (!waits) {
        tell(agent, TASK_DO_TRY_ALL);
    }
    return true;
}

/* Show what the agent can still reach. After a plan the policy has no more steps. */
static void try_all(enum outcome outcome)
{
    if (outcome == PLANNED) {
        tell(agent, TASK_DO_TRY_ALL);
    } else if (!change_while_waiting()) {
        return;
    }
    if (wait_for(agent)) {
        seL4_Word from_model = seL4_GetMR(0), from_web = seL4_GetMR(1);
        seL4_Word from_email = seL4_GetMR(2);
        printf("agent: model answered %lu, web answered %lu\n", (unsigned long)from_model,
               (unsigned long)from_web);
        if (slots[EMAIL] != 0) {
            printf("agent: email answered %lu\n", (unsigned long)from_email);
        }
    }
}

/* The task is over. Take back all that its agent was given, the last first, so that the tools
 * and their buffers are free for the next one. False if anything stays. */
static bool take_back(void)
{
    bool all = true;

    for (int i = TASK_STEPS - 1; i >= 0; i--) {
        const seL4_Word args[4] = {agent, issued[i], 0, 0};
        seL4_Word ignored;

        if (issued[i] != 0) {
            all = ask_monitor(names[policy[i].object], " taken back", AGENTIC_OP_REVOKE, 2, args,
                              &ignored)
                  && all;
        }
        issued[i] = 0;
    }
    for (int i = 0; i < SLOTS; i++) {
        slots[i] = 0;
    }
    return all;
}

/* Get ready for task `n`: another agent, with a brief, a workspace and a policy of its own. */
static void next_task(seL4_Word n)
{
    const seL4_Word its_brief = TASK_STORE_OF(TASK_BRIEF, n);

    task = n;
    agent = TASK_PD_AGENT + n;
    policy = ((policy_t *)ALLOWED_VADDR)[n];
    brief = (const volatile struct task_brief *)TASK_READ_VADDR(its_brief);
    printf("supervisor: task %lu in domain %lu\n", (unsigned long)task + 1, (unsigned long)agent);
    read_store(TASK_BRIEF, its_brief);
    read_store(TASK_WORKSPACE, TASK_STORE_OF(TASK_WORKSPACE, n));
    sent_before = sink()->count;
}

/* Is there a task `n`? There always is a first one, even if its policy gives the agent nothing. */
static bool has_task(seL4_Word n)
{
    return n == 0 || (n < TASK_COUNT && ((policy_t *)ALLOWED_VADDR)[n][0].when != 0);
}

/* Do the present task, show what came of it, and take everything back. False if anything
 * stays. */
static bool finish_task(void)
{
    enum outcome outcome = do_task();

    show("workspace", (const volatile char *)TASK_READ_VADDR(TASK_STORE_OF(TASK_WORKSPACE, task)),
         TASK_PAGE);
    const uint64_t shown = sink()->count;
    show_sent();
    if (outcome == PLANNED || (outcome == FINISHED && policy_has(TASK_WHEN_LAST_CALL))) {
        try_all(outcome);
    }
    const bool all = take_back();
    close_messages(shown);
    return all;
}

int main(void)
{
    agentic_console_open(CONSOLE_VADDR);
#ifdef AGENTIC_TEST_SEED
    printf("supervisor: this image is for tests, and its random numbers are not secret\n");
#endif

    read_store(TASK_OUTBOX, TASK_OUTBOX);
    for (seL4_Word n = 0; has_task(n); n++) {
        next_task(n);
        if (!finish_task()) {
            printf("supervisor: the next task cannot start\n");
            break;
        }
    }
    printf("supervisor: done\n");
    for (;;) {
        (void)wait_for(agent);
    }
}

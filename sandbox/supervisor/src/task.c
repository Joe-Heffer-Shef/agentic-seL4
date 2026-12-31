/*
 * supervisor-task: the supervisor of the agent image. For each task it takes the next agent,
 * whose domain and stores nothing has used before. It gives the agent what the task's policy
 * says, when the policy says so, waits for it to finish, and shows what it wrote and sent. It
 * then takes everything back, and never uses that domain again.
 *
 * The agent is assumed to be hostile, so nothing here waits for it without a limit. A clock
 * domain signals this one once a second, and a task that takes too long is over. The
 * supervisor never blocks to send to an agent either.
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

static const struct task_rules *const rules = (const struct task_rules *)ALLOWED_VADDR;

/* The present task: its number, its agent's domain, its brief and its policy. */
static seL4_Word task;
static seL4_Word agent;
static const volatile struct task_brief *brief;
static const struct task_step *policy;

/* How many more signals from the clock the present task may last. */
static seL4_Word seconds_left;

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

/* Has the probe still to signal that the agents have had their turn? */
static bool probe_at_work;

/* Take note of signals. Returns whether `badge` had any. No report has such a badge. */
static bool take_signals(seL4_Word badge)
{
    if ((badge & TASK_EVENT_TICK) != 0) {
        seconds_left -= seconds_left != 0;
    }
    if ((badge & TASK_EVENT_TURNS) != 0) {
        probe_at_work = false;
    }
    return (badge & (TASK_EVENT_TICK | TASK_EVENT_TURNS)) != 0;
}

/* The next report or fault that waits on an endpoint, or 0 if there is none. */
static seL4_Word look_at(seL4_CPtr endpoint)
{
    seL4_Word badge;

    do {
        badge = 0;
        seL4_NBRecv(endpoint, &badge);
    } while (take_signals(badge));
    return badge;
}

static void show_fault(seL4_Word badge)
{
    printf("supervisor: domain %lu has faulted\n", (unsigned long)(badge - BADGE_FAULT(0)) / 2);
}

/* Show one fault of a domain that is not an agent, if there is any. */
static void look_for_faults(void)
{
    const seL4_Word badge = look_at(SLOT_REPORTS);

    if (badge != 0) {
        show_fault(badge);
    }
}

static void wait_for_probe(void)
{
    for (int ticks = 0; probe_at_work && ticks < TASK_PROBE_TICKS;) {
        seL4_Word badge = 0;

        seL4_Wait(TASK_SLOT_EVENTS, &badge);
        (void)take_signals(badge);
        ticks += (badge & TASK_EVENT_TICK) != 0;
    }
}

/* Let every agent have its turn on the processor. An honest agent has then done what it can
 * do without an answer from outside. This does not receive from the agent, which could
 * otherwise use the supervisor's time to keep its own turn. If the agent finds another way to
 * hold up the probe, the clock ends this. */
static void let_agents_run(void)
{
    wait_for_probe(); /* if it still works for an earlier task */
    if (!probe_at_work) {
        probe_at_work = true;
        seL4_Signal(SLOT_COMMANDS_TO(TASK_PD_PROBE));
        wait_for_probe();
    }
}

/* The last command to the present agent. */
static seL4_Word last_command;

/* The kernel drops the command if the agent is not waiting for one, so this never blocks. */
static void send_command(void)
{
    for (int i = 0; i < SLOTS; i++) {
        seL4_SetMR(i, SLOT_GRANT(slots[i]));
    }
    seL4_NBSend(SLOT_COMMANDS_TO(agent), seL4_MessageInfo_new(last_command, 0, 0, SLOTS));
}

/* Give the agent a command, once it has had the time to wait for one. */
static void tell(seL4_Word command)
{
    let_agents_run();
    last_command = command;
    send_command();
}

/* Is this badge a report, and not a fault? */
static bool is_report(seL4_Word badge)
{
    if (badge == BADGE_FAULT(agent)) {
        show_fault(badge);
    }
    return badge == BADGE_REPORT(agent);
}

/* Wait for the agent's report on its last command. Its values are then in the message
 * registers. False if the agent has faulted, or if the task has taken too long. A faulted
 * agent stays stopped until the monitor next takes something from it. Every message from the
 * agent ends this, so an agent that sends many only shortens its own task. */
static bool wait_for_agent(void)
{
    while (seconds_left != 0) {
        seL4_Word badge = 0;

        seL4_Recv(TASK_SLOT_REPORTS_OF(agent), &badge);
        if (!take_signals(badge)) {
            return is_report(badge);
        }
        look_for_faults();
        if (seconds_left != 0) {
            /* In case the command was dropped. An agent that got it is at work or has a report
             * to send, and does not wait for a command, so it cannot get it twice. */
            send_command();
        }
    }
    printf("supervisor: the agent has run out of time\n");
    return false;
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

/* Let the agent work on a prompt. It has stopped if it has faulted or run out of time. */
static enum outcome run(seL4_Word command)
{
    tell(command);
    if (!wait_for_agent()) {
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
    tell(TASK_DO_PLAN);
    if (!wait_for_agent()) {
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

/* Carry out the last steps while the agent waits for the model. Once the agents have had their
 * turn, the agent's call is held, and the prompt has been sent. If the request failed at once,
 * let the agent try again afterwards. False if the agent has stopped. */
static bool change_while_waiting(void)
{
    tell(TASK_DO_ASK_AGAIN);
    let_agents_run();
    const seL4_Word badge = look_at(TASK_SLOT_REPORTS_OF(agent));
    const bool waits = badge == 0;
    if (!waits && !is_report(badge)) {
        return false;
    }
    printf("supervisor: the agent %s\n",
           waits ? "waits for the model" : "had no answer to wait for");
    if (!follow_policy(TASK_WHEN_LAST_CALL)) {
        return false;
    }
    printf(TASK_LAST_STEPS_TEXT "\n");
    if (!waits) {
        tell(TASK_DO_TRY_ALL);
    }
    return true;
}

/* Show what the agent can still reach. After a plan the policy has no more steps. */
static void try_all(enum outcome outcome)
{
    if (outcome == PLANNED) {
        tell(TASK_DO_TRY_ALL);
    } else if (!change_while_waiting()) {
        return;
    }
    if (wait_for_agent()) {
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
    policy = rules->policy[n];
    brief = (const volatile struct task_brief *)TASK_READ_VADDR(its_brief);
    printf("supervisor: task %lu in domain %lu\n", (unsigned long)task + 1, (unsigned long)agent);
    read_store(TASK_BRIEF, its_brief);
    read_store(TASK_WORKSPACE, TASK_STORE_OF(TASK_WORKSPACE, n));
    sent_before = sink()->count;
    /* One more, because the first signal can come at once. */
    seconds_left = 1 + (rules->seconds != 0 ? rules->seconds : TASK_SECONDS);
}

/* Is there a task `n`? There always is a first one, even if its policy gives the agent nothing. */
static bool has_task(seL4_Word n)
{
    return n == 0 || (n < TASK_COUNT && rules->policy[n][0].when != 0);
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
    look_for_faults();
    printf("supervisor: done\n");
    for (;;) {
        seL4_Word badge = 0;

        seL4_Recv(SLOT_REPORTS, &badge);
        if (!take_signals(badge)) {
            show_fault(badge);
        }
    }
}

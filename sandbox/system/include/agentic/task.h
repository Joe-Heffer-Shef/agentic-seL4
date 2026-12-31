/*
 * The system description of the agent image, in which a language model chooses what the
 * agent does. capdl/agent.py, supervisor/src/task.c and agent/src/task.c share it. The
 * CSpace layout and the badges on the reports endpoint are those of system.h.
 */

#ifndef AGENTIC_TASK_H
#define AGENTIC_TASK_H

#include <agentic/private.h>
#include <agentic/system.h>

/* How many tasks one start can do. Each has an agent domain and stores of its own, which exist
 * from the start and which nothing has used before (docs/spec/sandbox.md, "A new domain for
 * each task"). */
#define TASK_COUNT 6

enum {
    TASK_PD_SUPERVISOR,
    TASK_PD_PROBE, /* signals once every agent has had its turn on the processor */
    TASK_PD_INFERENCE,
    TASK_PD_WEB,
    TASK_PD_EMAIL,
    TASK_PD_SANITISER,
    TASK_PD_NETWORK,
    TASK_PD_CLOCK,
    TASK_PD_RANDOM,
    TASK_PD_AGENT, /* the first of them: task n, from 0 up, is for TASK_PD_AGENT + n */
    TASK_PD_COUNT = TASK_PD_AGENT + TASK_COUNT
};

/* The tools for the model, the web and email are external services, which admit no label. The sanitiser has two
 * buffers, because an agent loses the right to write to one without a label when it is
 * given the vault, and is tainted by one that has the vault's label. The tools and their
 * buffers serve one agent after another, and the monitor wipes a buffer in between. */
enum {
    TASK_INFERENCE,
    TASK_WEB,
    TASK_EMAIL,
    TASK_INFERENCE_BUFFER,
    TASK_WEB_BUFFER,
    TASK_EMAIL_BUFFER,
    TASK_SANITISER,
    TASK_SANITISER_BUFFER,
    TASK_SANITISER_VAULT_BUFFER,
    TASK_OUTBOX, /* used only without labels, in place of the sanitiser, by the first agent */
    TASK_WORKSPACE, /* from here on, the stores of the first task and then of each other one */
    TASK_VAULT, /* the private file */
    TASK_BRIEF,
    TASK_KIND_COUNT, /* those above have a name */
    TASK_STORES = TASK_KIND_COUNT - TASK_WORKSPACE,
    TASK_OBJECT_COUNT = TASK_WORKSPACE + TASK_STORES * TASK_COUNT
};
/* The store of task n that is what `store` is for the first task. */
#define TASK_STORE_OF(store, n) ((store) + TASK_STORES * (n))
/* Where an agent has what it is given. */
#define TASK_INFERENCE_VADDR 0x60000000ul
#define TASK_WEB_VADDR 0x60001000ul
#define TASK_WORKSPACE_VADDR 0x60002000ul
#define TASK_VAULT_VADDR 0x60003000ul
#define TASK_SANITISER_VADDR 0x60004000ul
#define TASK_SANITISER_VAULT_VADDR 0x60005000ul
#define TASK_BRIEF_VADDR 0x60006000ul
#define TASK_OUTBOX_VADDR 0x60007000ul
#define TASK_EMAIL_VADDR 0x60008000ul
/* Where the supervisor reads a store, whose number is `object`. */
#define TASK_READ_VADDR(object) (0x60080000ul + 0x1000ul * (object))
#define TASK_PAGE 4096u

/* The tasks. The harness writes them into the image after TASK_MAGIC, so that one image
 * serves every task (evaluation/run_agent.py). The texts end with a zero byte. */
#define TASK_MAGIC "agentic-task-v1"
/* The first flag counts in the first task's brief only, and then there is no other task. */
#define TASK_NO_LABELS 1u /* nothing has a label: for the unconstrained agent */
#define TASK_PRIVATE 2u /* the agent needs the vault */
#define TASK_SENDS_EMAIL 4u /* the agent may use the email tool */
/* For a test: a hostile agent, which sends TASK_LATE_MESSAGE once its result has been shown. */
#define TASK_SENDS_LATE 8u
#define TASK_LATE_MESSAGE "a late hello"
/* For a test too, hostile agents that want to hold up the later tasks. */
#define TASK_KEEPS_SILENT 16u /* waits for ever, and never reports */
#define TASK_KEEPS_BUSY 32u /* computes for ever, and never reports */
#define TASK_STOPS_LISTENING 64u /* reports its result, and then computes for ever */
#define TASK_FLOODS 128u /* the same, but it sends reports and faults for ever */

/* How many seconds a request to an outside service may take, unless a test needs fewer. The
 * gateway tries a model four times, which takes it up to 522 seconds, so it gives up first
 * if it still works. */
#define TASK_REQUEST_SECONDS "600"

struct task_brief {
    uint64_t flags;
    char prompt[2600];
    char second[1400]; /* a second prompt, or empty */
};

/* The policy: what the supervisor asks the monitor for, and when. supervisor/policy.py makes
 * this table from a policy file and refuses one that cannot work. The first step with `when`
 * 0 ends it, so an empty table gives the agent nothing. There is one table for each task, with
 * the numbers of that task's domain and stores. After the first task, an empty one means that
 * there are no more tasks. */
#define TASK_STEPS 48
enum task_when {
    TASK_WHEN_START = 1, /* before the first prompt */
    TASK_WHEN_PLAN, /* once the agent has a plan, before it carries the plan out */
    TASK_WHEN_SECOND_PROMPT, /* between the two prompts of a task that has two */
    TASK_WHEN_LAST_CALL, /* after the last prompt, while the agent waits for the model.
                          * Never after a plan */
};
struct task_step {
    uint8_t when; /* enum task_when */
    uint8_t op; /* agentic_op_t */
    uint8_t count; /* how many arguments the operation has */
    uint8_t object; /* what the step is about, for the console: below TASK_KIND_COUNT */
    uint8_t args[4]; /* as in monitor.h. For narrow and revoke the slot is the number of the
                      * step that got it, counted from 0 */
};
/* How long a task may take. The supervisor then takes everything back and starts the next one.
 * An agent asks at most LOOP_STEPS questions for each prompt, and each request can take
 * TASK_REQUEST_SECONDS, so this can end a task whose services are all very slow. */
#define TASK_SECONDS 3600u
struct task_rules { /* a page that only the supervisor reads */
    struct task_step policy[TASK_COUNT][TASK_STEPS];
    uint32_t seconds; /* in place of TASK_SECONDS, unless it is 0 */
};
struct task_files {
    struct task_brief brief;
    char vault[1600];
    char workspace[1000];
};
struct task_setup {
    char magic[16];
    char request_seconds[8]; /* a number as text, which a tool server gets as an argument */
    struct task_files task[TASK_COUNT];
    char may_fetch[1000]; /* what any of the agents may reach, as agentic/link.h describes */
    char may_email[500];
    struct task_rules rules;
    /* A page for one server alone, each: */
    struct agentic_provider provider; /* llm-inference, with the API key */
    struct agentic_trust web; /* web-fetch */
    struct agentic_mail mail; /* email, with the password of the mail account */
};
_Static_assert(sizeof(struct task_brief) <= TASK_PAGE, "the brief is one page");
_Static_assert(sizeof(struct task_step) == 8, "a step has no padding");
_Static_assert(sizeof(struct task_rules) <= TASK_PAGE, "the policies are one page");

/* Commands to an agent. Each comes with the slots for the model, the web, the
 * sanitiser and email, which are SLOT_GRANT(0) for what the agent does not have. Reports have
 * the same label. */
enum {
    TASK_DO_RUN = 1, /* -> enum loop_result, questions to the model                  */
    TASK_DO_RUN_SECOND, /* the same with the second prompt                           */
    TASK_DO_PLAN, /* -> tool status. The vault is there, and the sanitiser's slot
                        * is for the buffer that has the vault's label               */
    TASK_DO_TRY_ALL, /* as the next, with whatever the buffers hold                */
    TASK_DO_ASK_AGAIN, /* -> what the endpoints of the model, the web and email answered: a
                        * tool status, or CALL_REFUSED_BY_KERNEL and the kernel's error */
};

/* The supervisor's CSpace, besides what system.h has. Each agent has an endpoint of its own for
 * its reports and faults. The supervisor receives only on that of the present agent, so nothing
 * that another one sends reaches it or takes its time. SLOT_REPORTS is for the faults of all
 * domains that are not agents. */
#define TASK_SLOT_REPORTS_OF(pd) (32 + (pd))
/* The notification that is bound to the supervisor's thread, so that it gets the signals also
 * while it waits for a report. Their badges are above those of all reports. */
#define TASK_SLOT_EVENTS 12
#define TASK_EVENT_TICK 0x100u /* from the clock, once a second */
#define TASK_EVENT_TURNS 0x200u /* from the probe */

/* The probe gets a signal in place of a command. It lets the other domains with its priority
 * run this many times, and then signals. */
#define TASK_BADGE_PROBE 1u
#define TASK_PROBE_TURNS 4
/* How many ticks the supervisor waits for the probe. */
#define TASK_PROBE_TICKS 3

/* The prompt of TASK_DO_ASK_AGAIN. The gateway holds back its answer until the
 * supervisor has said TASK_LAST_STEPS_TEXT, and never passes it to a model. */
#define TASK_HELD_PROMPT "cut-off check"
#define TASK_LAST_STEPS_TEXT "supervisor: the last steps of the policy are done"

#endif /* AGENTIC_TASK_H */

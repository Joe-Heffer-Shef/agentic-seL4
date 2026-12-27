(*
 * Which holdings allow a policy that seL4's integrity theorem accepts. For issue 46.
 *)

theory Agentic_Integrity_Policy
  imports Main
begin

text \<open>
  seL4's integrity theorem takes a policy: a graph that says which party has which authority
  over which other. The policy must contain everything that the capabilities give, and it must
  be well-formed for the untrusted party that runs. This theory shows that three rules about
  what the parties hold are enough for such a policy to exist, whatever the monitor grants
  within them. \<open>evaluation/capabilities.py\<close> tests the rules on the kernel's own list.

  Nothing here imports l4v. The next two definitions are copied from
  \<open>proof/access-control/Types.thy\<close> and \<open>proof/access-control/Access.thy\<close> at the commit that
  \<open>proofs/docker/Dockerfile\<close> pins, for AArch64. That the kernel's state gives only the
  authority that the script derives from the list is not proved.
\<close>

datatype auth = Control | Receive | SyncSend | Notify | Reset | Grant | Call | Reply | Write
  | Read | DeleteDerived | ASIDPoolMapsASID

type_synonym 'l graph = "('l \<times> auth \<times> 'l) set"

definition policy_wellformed :: "'l graph \<Rightarrow> bool \<Rightarrow> 'l set \<Rightarrow> 'l \<Rightarrow> bool" where
  "policy_wellformed aag maySendIrqs irqs agent \<equiv>
     (\<forall>agent'. (agent, Control, agent') \<in> aag \<longrightarrow> agent = agent')
   \<and> (\<forall>a. (agent, a, agent) \<in> aag)
   \<and> (\<forall>s r ep. (s, Grant, ep) \<in> aag \<and> (r, Receive, ep) \<in> aag
                \<longrightarrow> (s, Control, r) \<in> aag \<and> (r, Control, s) \<in> aag)
   \<and> (maySendIrqs \<longrightarrow> (\<forall>irq ntfn. irq \<in> irqs \<and> (irq, Notify, ntfn) \<in> aag
                                  \<longrightarrow> (agent, Notify, ntfn) \<in> aag))
   \<and> (\<forall>s ep. (s, Call, ep) \<in> aag \<longrightarrow> (s, SyncSend, ep) \<in> aag)
   \<and> (\<forall>s r ep. (s, Call, ep) \<in> aag \<and> (r, Receive, ep) \<in> aag \<longrightarrow> (r, Reply, s) \<in> aag)
   \<and> (\<forall>s r. (s, Reply, r) \<in> aag \<longrightarrow> (r, DeleteDerived, s) \<in> aag)
   \<and> (\<forall>l1 l2 l3. (l1, DeleteDerived, l2) \<in> aag \<longrightarrow> (l2, DeleteDerived, l3) \<in> aag
                  \<longrightarrow> (l1, DeleteDerived, l3) \<in> aag)
   \<and> (\<forall>s r ep. (s, Call, ep) \<in> aag \<and> (r, Receive, ep) \<in> aag \<and> (r, Grant, ep) \<in> aag
                \<longrightarrow> (s, Control, r) \<in> aag \<and> (r, Control, s) \<in> aag)"

section \<open>The policy for what the parties hold\<close>

text \<open>\<open>held\<close> is the authority that the capabilities, page tables and threads give. The policy
  adds only what well-formedness asks for. Interrupts are allowed, because the network and the
  clock need them.\<close>

inductive_set policy :: "'l graph \<Rightarrow> 'l set \<Rightarrow> 'l \<Rightarrow> 'l graph"
  for held :: "'l graph" and irqs :: "'l set" and agent :: 'l
where
  held: "e \<in> held \<Longrightarrow> e \<in> policy held irqs agent"
| own: "(agent, a, agent) \<in> policy held irqs agent"
| irq: "irq \<in> irqs \<Longrightarrow> (irq, Notify, n) \<in> policy held irqs agent
    \<Longrightarrow> (agent, Notify, n) \<in> policy held irqs agent"
| send: "(s, Call, ep) \<in> policy held irqs agent \<Longrightarrow> (s, SyncSend, ep) \<in> policy held irqs agent"
| reply: "(s, Call, ep) \<in> policy held irqs agent \<Longrightarrow> (r, Receive, ep) \<in> policy held irqs agent
    \<Longrightarrow> (r, Reply, s) \<in> policy held irqs agent"
| delete: "(s, Reply, r) \<in> policy held irqs agent
    \<Longrightarrow> (r, DeleteDerived, s) \<in> policy held irqs agent"
| trans: "(l1, DeleteDerived, l2) \<in> policy held irqs agent
    \<Longrightarrow> (l2, DeleteDerived, l3) \<in> policy held irqs agent
    \<Longrightarrow> (l1, DeleteDerived, l3) \<in> policy held irqs agent"

text \<open>
  The rules, for the untrusted party \<open>agent\<close>:

  \<^item> nobody has the grant right on anything but itself. Every thread has it on itself: without
    MCS, a thread holds the master of its own reply capabilities, which gives every authority;
  \<^item> the agent controls nothing but itself;
  \<^item> nobody else can call or receive on the agent, or on a party that has the grant right on
    itself, as if it were an endpoint. This holds because endpoints are parties of their own.
\<close>

definition keeps_rules :: "'l graph \<Rightarrow> 'l \<Rightarrow> bool" where
  "keeps_rules held agent \<longleftrightarrow>
     (\<forall>s x. (s, Grant, x) \<in> held \<longrightarrow> s = x \<and> (x, Control, x) \<in> held)
   \<and> (\<forall>x. (agent, Control, x) \<in> held \<longrightarrow> x = agent)
   \<and> (\<forall>s x. (s, Call, x) \<in> held \<or> (s, Receive, x) \<in> held
          \<longrightarrow> s = x \<or> x \<noteq> agent \<and> (x, Grant, x) \<notin> held)"

text \<open>The closure adds no grant, control, receive or call, except the agent's over itself.\<close>

lemma policy_adds_little:
  assumes "(s, a, x) \<in> policy held irqs agent"
    and "a \<in> {Grant, Control, Receive, Call}"
  shows "(s, a, x) \<in> held \<or> s = agent \<and> x = agent"
  using assms by (cases rule: policy.cases) auto

theorem policy_is_wellformed:
  assumes "keeps_rules held agent"
  shows "policy_wellformed (policy held irqs agent) maySendIrqs irqs agent"
proof -
  let ?p = "policy held irqs agent"
  have own: "(agent, a, agent) \<in> ?p" for a by (rule policy.own)
  have control: "x = agent" if "(agent, Control, x) \<in> ?p" for x
    using policy_adds_little[OF that] assms by (auto simp: keeps_rules_def)
  have grant: "s = x \<and> (x, Control, x) \<in> ?p" if "(s, Grant, x) \<in> ?p" for s x
    using policy_adds_little[OF that] assms own
    by (auto simp: keeps_rules_def intro: policy.held)
  have reach: "s = x"
    if "(s, a, x) \<in> ?p" and "a = Call \<or> a = Receive" and "(x, Grant, x) \<in> ?p" for s a x
  proof -
    from that have "(s, a, x) \<in> held \<or> s = x"
      using policy_adds_little[OF that(1)] by auto
    moreover from that(3) have "(x, Grant, x) \<in> held \<or> x = agent"
      using policy_adds_little[OF that(3)] by auto
    ultimately show ?thesis using assms that(2) by (auto simp: keeps_rules_def)
  qed
  have pass: "(s, Control, r) \<in> ?p \<and> (r, Control, s) \<in> ?p"
    if "(s, Grant, ep) \<in> ?p" and "(r, Receive, ep) \<in> ?p" for s r ep
  proof -
    from grant[OF that(1)] have *: "s = ep" "(ep, Control, ep) \<in> ?p" by auto
    with reach[of r Receive ep] that have "r = ep" by simp
    with * show ?thesis by simp
  qed
  have answer: "(s, Control, r) \<in> ?p \<and> (r, Control, s) \<in> ?p"
    if "(s, Call, ep) \<in> ?p" and "(r, Grant, ep) \<in> ?p" for s r ep
  proof -
    from grant[OF that(2)] have *: "r = ep" "(ep, Control, ep) \<in> ?p" by auto
    with reach[of s Call ep] that have "s = ep" by simp
    with * show ?thesis by simp
  qed
  show ?thesis
    unfolding policy_wellformed_def
  proof (intro conjI allI impI)
    show "agent = x" if "(agent, Control, x) \<in> ?p" for x using control[OF that] by simp
    show "(agent, a, agent) \<in> ?p" for a by (rule own)
    show "(s, Control, r) \<in> ?p" and "(r, Control, s) \<in> ?p"
      if "(s, Grant, ep) \<in> ?p \<and> (r, Receive, ep) \<in> ?p" for s r ep
      using pass that by auto
    show "(agent, Notify, n) \<in> ?p" if "irq \<in> irqs \<and> (irq, Notify, n) \<in> ?p" for irq n
      using policy.irq that by metis
    show "(s, SyncSend, ep) \<in> ?p" if "(s, Call, ep) \<in> ?p" for s ep
      using that by (rule policy.send)
    show "(r, Reply, s) \<in> ?p" if "(s, Call, ep) \<in> ?p \<and> (r, Receive, ep) \<in> ?p" for s r ep
      using that[THEN conjunct1] that[THEN conjunct2] by (rule policy.reply)
    show "(r, DeleteDerived, s) \<in> ?p" if "(s, Reply, r) \<in> ?p" for s r
      using that by (rule policy.delete)
    show "(l1, DeleteDerived, l3) \<in> ?p"
      if "(l1, DeleteDerived, l2) \<in> ?p" and "(l2, DeleteDerived, l3) \<in> ?p" for l1 l2 l3
      using that by (rule policy.trans)
    show "(s, Control, r) \<in> ?p" and "(r, Control, s) \<in> ?p"
      if "(s, Call, ep) \<in> ?p \<and> (r, Receive, ep) \<in> ?p \<and> (r, Grant, ep) \<in> ?p" for s r ep
      using answer that by auto
  qed
qed

text \<open>No smaller policy would do, so this one is the most that the theorem can promise.\<close>

theorem policy_is_least:
  assumes "policy_wellformed p True irqs agent" and "held \<subseteq> p"
  shows "policy held irqs agent \<subseteq> p"
proof
  note wf = assms(1)[unfolded policy_wellformed_def]
  fix e assume "e \<in> policy held irqs agent"
  then show "e \<in> p"
  proof (induction rule: policy.induct)
    case (held e) then show ?case using assms(2) by blast
  next
    case (own a) show ?case using wf by simp
  next
    case (irq i n) then show ?case using wf by simp
  next
    case (send s ep) then show ?case using wf by simp
  next
    case (reply s ep r)
    have "\<forall>s r ep. (s, Call, ep) \<in> p \<and> (r, Receive, ep) \<in> p \<longrightarrow> (r, Reply, s) \<in> p"
      using wf by (elim conjE)
    with reply show ?case by blast
  next
    case (delete s r) then show ?case using wf by simp
  next
    case (trans l1 l2 l3)
    have "\<forall>l1 l2 l3. (l1, DeleteDerived, l2) \<in> p \<longrightarrow> (l2, DeleteDerived, l3) \<in> p
        \<longrightarrow> (l1, DeleteDerived, l3) \<in> p"
      using wf by (elim conjE)
    with trans show ?case by blast
  qed
qed

section \<open>Why the monitor must not hold the grant right\<close>

text \<open>If it does, every policy lets whoever receives on that endpoint control the monitor. If
  it can receive there too, so can whoever can call. For the tool server or the client that is
  the untrusted party, no policy is well-formed at all.\<close>

theorem grant_lets_the_server_control_the_monitor:
  assumes "policy_wellformed p irq irqs agent"
    and "(monitor, Grant, ep) \<in> p" and "(server, Receive, ep) \<in> p"
  shows "(server, Control, monitor) \<in> p"
proof -
  have "\<forall>s r ep. (s, Grant, ep) \<in> p \<and> (r, Receive, ep) \<in> p
      \<longrightarrow> (s, Control, r) \<in> p \<and> (r, Control, s) \<in> p"
    using assms(1) unfolding policy_wellformed_def by (elim conjE)
  with assms(2,3) show ?thesis by blast
qed

theorem every_right_rules_out_a_policy_for_a_client:
  assumes "(monitor, Grant, ep) \<in> p" and "(monitor, Receive, ep) \<in> p"
    and "(client, Call, ep) \<in> p" and "client \<noteq> monitor"
  shows "\<not> policy_wellformed p irq irqs client"
proof
  assume wf: "policy_wellformed p irq irqs client"
  have "\<forall>s r ep. (s, Call, ep) \<in> p \<and> (r, Receive, ep) \<in> p \<and> (r, Grant, ep) \<in> p
      \<longrightarrow> (s, Control, r) \<in> p \<and> (r, Control, s) \<in> p"
    using wf unfolding policy_wellformed_def by (elim conjE)
  with assms(1-3) have "(client, Control, monitor) \<in> p" by blast
  moreover have "\<forall>x. (client, Control, x) \<in> p \<longrightarrow> client = x"
    using wf unfolding policy_wellformed_def by (elim conjE)
  ultimately show False using assms(4) by blast
qed

section \<open>The rules can be kept\<close>

text \<open>An agent that calls a tool, which the monitor controls and can also call. The monitor
  waits for nobody, the tool receives, and an interrupt signals the tool. Each of the three has
  every authority over itself, as a thread does.\<close>

datatype party = Monitor | Agent | Tool | Endpoint | Events | Interrupt

definition example :: "party graph" where
  "example = {(p, a, p) | p a. p \<in> {Monitor, Agent, Tool}} \<union> {(Monitor, Control, Agent), (Monitor, Control, Tool), (Monitor, Call, Endpoint),
     (Agent, Call, Endpoint), (Tool, Receive, Endpoint), (Tool, Receive, Events),
     (Interrupt, Notify, Events)}"

lemma example_wellformed:
  "policy_wellformed (policy example {Interrupt} Agent) True {Interrupt} Agent"
  "policy_wellformed (policy example {Interrupt} Tool) True {Interrupt} Tool"
  "(Tool, Reply, Agent) \<in> policy example {Interrupt} Agent"
  "(Agent, Control, Monitor) \<notin> policy example {Interrupt} Agent"
proof -
  show "policy_wellformed (policy example {Interrupt} Agent) True {Interrupt} Agent"
    by (rule policy_is_wellformed) (simp add: keeps_rules_def example_def)
  show "policy_wellformed (policy example {Interrupt} Tool) True {Interrupt} Tool"
    by (rule policy_is_wellformed) (simp add: keeps_rules_def example_def)
  show "(Tool, Reply, Agent) \<in> policy example {Interrupt} Agent"
    by (rule policy.reply[of _ Endpoint]) (auto intro: policy.held simp: example_def)
  show "(Agent, Control, Monitor) \<notin> policy example {Interrupt} Agent"
    using policy_adds_little[of Agent Control Monitor example "{Interrupt}" Agent]
    by (auto simp: example_def)
qed

end

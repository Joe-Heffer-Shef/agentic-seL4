(*
 * What the kernel has to show after each call of the platform layer, whatever the kernel is.
 *
 * Two proofs meet here. proofs/refinement/ proves confidentiality for the monitor's C code on any
 * kernel that meets the conditions below. proofs/integrity/ proves them of seL4's abstract
 * specification. Each needs a large library of its own. This theory imports only HOL, so that both
 * can read it. proofs/joined/ loads both and puts the one result into the other.
 *)

theory Agentic_Kernel_View
  imports Main
begin

section \<open>What core.c is told\<close>

text \<open>
  What the platform layer promises \<open>core.c\<close> about the kernel and the tool servers. The fields are
  those of \<open>plat_state\<close> in \<open>Agentic_C_Plat.thy\<close>, without the two that say which calls can fail.
  \<open>'n\<close> is the type of the numbers that the C code uses for domains, objects, slots, rights and badges.
\<close>

type_synonym waiting = "(nat \<times> string \<times> string) list"
type_synonym 'n grants = "'n \<Rightarrow> 'n \<Rightarrow> ('n \<times> 'n \<times> 'n) option"

record 'n shown =
  s_running :: "'n \<Rightarrow> bool"
  s_grants :: "'n grants"             \<comment> \<open>domain, slot: object, rights and badge\<close>
  s_access :: "'n \<Rightarrow> 'n \<Rightarrow> 'n"         \<comment> \<open>object, domain: what the domain's mapping of a buffer allows\<close>
  s_contents :: "'n \<Rightarrow> string"
  s_queue :: "'n \<Rightarrow> waiting"
  s_inflight :: "'n \<Rightarrow> waiting"

text \<open>The calls in \<open>platform.h\<close>. The last asks a server to drop what came with a badge.\<close>

datatype (plugins only: code size) 'n plat_call =
    Plat_Suspend 'n
  | Plat_Resume 'n
  | Plat_Install 'n 'n 'n 'n 'n
  | Plat_Revoke 'n 'n
  | Plat_Narrow 'n 'n 'n
  | Plat_Cut_Off 'n 'n 'n
  | Plat_Map 'n 'n 'n
  | Plat_Unmap 'n 'n
  | Plat_Wipe 'n
  | Plat_Ask_Server 'n nat bool bool

definition set_grant :: "'n \<Rightarrow> 'n \<Rightarrow> ('n \<times> 'n \<times> 'n) option \<Rightarrow> 'n shown \<Rightarrow> 'n shown" where
  "set_grant d k x s = s\<lparr>s_grants := (s_grants s)(d := (s_grants s d)(k := x))\<rparr>"

definition set_rights :: "'n \<Rightarrow> 'n \<Rightarrow> 'n \<Rightarrow> 'n shown \<Rightarrow> 'n shown" where
  "set_rights d k r s = set_grant d k (map_option (\<lambda>(x, _, b). (x, r, b)) (s_grants s d k)) s"

definition set_access :: "'n \<Rightarrow> 'n \<Rightarrow> 'n \<Rightarrow> 'n shown \<Rightarrow> 'n shown" where
  "set_access d x r s = s\<lparr>s_access := (s_access s)(x := (s_access s x)(d := r))\<rparr>"

definition without_badge :: "nat \<Rightarrow> waiting \<Rightarrow> waiting" where
  "without_badge b = filter (\<lambda>(b', _, _). b' \<noteq> b)"

text \<open>What each call changes, if it works. Everything else stays as it is.\<close>

fun plat_effect :: "('n :: zero) plat_call \<Rightarrow> 'n shown \<Rightarrow> 'n shown" where
  "plat_effect (Plat_Suspend d) s = s\<lparr>s_running := (s_running s)(d := False)\<rparr>"
| "plat_effect (Plat_Resume d) s = s\<lparr>s_running := (s_running s)(d := True)\<rparr>"
| "plat_effect (Plat_Install d k x r b) s = set_grant d k (Some (x, r, b)) s"
| "plat_effect (Plat_Revoke d k) s = set_grant d k None s"
| "plat_effect (Plat_Narrow d k r) s = set_rights d k r s"
| "plat_effect (Plat_Cut_Off d k r) s = set_rights d k r s"
| "plat_effect (Plat_Map d x r) s = set_access d x r s"
| "plat_effect (Plat_Unmap d x) s = set_access d x 0 s"
| "plat_effect (Plat_Wipe x) s = s\<lparr>s_contents := (s_contents s)(x := '''')\<rparr>"
| "plat_effect (Plat_Ask_Server x b drain abort) s = s\<lparr>
     s_queue := (s_queue s)(x := if drain then without_badge b (s_queue s x) else s_queue s x),
     s_inflight := (s_inflight s)(x := if abort then without_badge b (s_inflight s x) else s_inflight s x)\<rparr>"

section \<open>What a domain can do between two requests\<close>

text \<open>
  A domain acts through its grants, and each action changes at most one thing that a state shows. It
  writes to a buffer or store, or leaves a message for a tool. seL4 puts the badge of the grant on that message. The message waits
  in the queue if the domain only sends it, and in \<open>s_inflight\<close> if the domain waits for an answer.

  \<open>domain_changes R d name s s'\<close> says that one action of the domain with number \<open>d\<close> can change \<open>s\<close> to \<open>s'\<close>. \<open>R\<close> says
  which objects are tools and which are memory, what the bits of a right mean, and which slots a domain has.
  \<open>proofs/refinement/\<close> shows that a domain in the C proof can change exactly this. \<open>proofs/integrity/\<close> shows that a domain on seL4
  can leave no message but these.
\<close>

record 'n domain_rules =
  r_tool :: "'n \<Rightarrow> bool"
  r_memory :: "'n \<Rightarrow> bool"
  r_writes :: "'n \<Rightarrow> bool"
  r_calls :: "'n \<Rightarrow> bool"
  r_slot :: "'n \<Rightarrow> bool"
  r_number :: "'n \<Rightarrow> nat"     \<comment> \<open>the number that a badge stands for\<close>

inductive domain_changes :: "('n :: zero) domain_rules \<Rightarrow> 'n \<Rightarrow> string \<Rightarrow> 'n shown \<Rightarrow> 'n shown \<Rightarrow> bool" for R d name s where
  domain_nothing: "domain_changes R d name s s"
| domain_writes: "s_grants s d k = Some (x, r, b) \<Longrightarrow> r_slot R k \<Longrightarrow> r_memory R x \<Longrightarrow> r_writes R r
    \<Longrightarrow> domain_changes R d name s (s\<lparr>s_contents := (s_contents s)(x := t)\<rparr>)"
| domain_sends: "s_grants s d k = Some (x, r, b) \<Longrightarrow> r_slot R k \<Longrightarrow> r_tool R x \<Longrightarrow> r_writes R r \<Longrightarrow> b \<noteq> 0
    \<Longrightarrow> domain_changes R d name s (s\<lparr>s_queue := (s_queue s)(x := s_queue s x @ [(r_number R b, name, t)])\<rparr>)"
| domain_calls: "s_grants s d k = Some (x, r, b) \<Longrightarrow> r_slot R k \<Longrightarrow> r_tool R x \<Longrightarrow> r_calls R r \<Longrightarrow> b \<noteq> 0
    \<Longrightarrow> domain_changes R d name s (s\<lparr>s_inflight := (s_inflight s)(x := s_inflight s x @ [(r_number R b, name, t)])\<rparr>)"

section \<open>What a tool server can do between two requests\<close>

text \<open>
  A server handles messages of its tool, or writes to a buffer. \<open>server_effect x act s\<close> is what \<open>s\<close> becomes when the server of the tool
  \<open>x\<close> does \<open>act\<close>. A message is found by its badge. A server also takes a call out of the kernel and answers it later. The
  core sees nothing of that, so it is not listed. \<open>proofs/refinement/\<close> shows that a server in the C proof does exactly these.
\<close>

datatype 'n server_act =
    Rests
  | Takes nat             \<comment> \<open>one message, which gets no answer\<close>
  | Takes_All
  | Answers nat           \<comment> \<open>one call\<close>
  | Answers_All
  | Fills 'n string       \<comment> \<open>writes to a buffer\<close>

definition first_with :: "nat \<Rightarrow> waiting \<Rightarrow> (nat \<times> string \<times> string) option" where
  "first_with b w = find (\<lambda>(b', _, _). b' = b) w"

definition without_first :: "nat \<Rightarrow> waiting \<Rightarrow> waiting" where
  "without_first b w = (case first_with b w of None \<Rightarrow> w | Some m \<Rightarrow> remove1 m w)"

fun server_effect :: "'n \<Rightarrow> 'n server_act \<Rightarrow> 'n shown \<Rightarrow> 'n shown" where
  "server_effect x Rests s = s"
| "server_effect x (Takes b) s = (if first_with b (s_queue s x) = None
     then s\<lparr>s_inflight := (s_inflight s)(x := without_first b (s_inflight s x))\<rparr>
     else s\<lparr>s_queue := (s_queue s)(x := without_first b (s_queue s x))\<rparr>)"
| "server_effect x Takes_All s = s\<lparr>s_queue := (s_queue s)(x := [])\<rparr>"
| "server_effect x (Answers b) s = s\<lparr>s_inflight := (s_inflight s)(x := without_first b (s_inflight s x))\<rparr>"
| "server_effect x Answers_All s = s\<lparr>s_inflight := (s_inflight s)(x := [])\<rparr>"
| "server_effect x (Fills y t) s = s\<lparr>s_contents := (s_contents s)(y := t)\<rparr>"

lemma others_stay:
  assumes "m \<in> set w" "fst m \<noteq> b" shows "m \<in> set (without_first b w)"
proof (cases "first_with b w")
  case (Some n)
  then have "fst n = b" unfolding first_with_def by (auto simp: find_Some_iff)
  then have "m \<noteq> n" using assms(2) by blast
  then show ?thesis using assms(1) Some by (simp add: without_first_def)
qed (use assms in \<open>simp add: without_first_def\<close>)

section \<open>A kernel\<close>

text \<open>
  A kernel, with all that runs on it but the monitor. \<open>'k\<close> is the type of its states, \<open>'e\<close> of what a
  domain or a tool server can be asked to do in a run, and \<open>'t\<close> of what the programs have been told.

  \<^item> \<open>k_does K c\<close> relates the states before and after a call that works. It includes all
    that the kernel, the domains and the servers do before the core gets its answer.
  \<^item> \<open>k_acts K e\<close> is a step of a domain or a server, and \<open>k_quiet K\<close> any other step between two
    requests.
  \<^item> The other fields say what a state shows. \<open>k_tools\<close> is about grants of tools, for which the holder has
    capabilities, and \<open>k_memory\<close> about grants of buffers and stores, for which it has none.
\<close>

record ('k, 'n, 'e, 't) kernel =
  k_does :: "'n plat_call \<Rightarrow> ('k \<times> 'k) set"
  k_acts :: "'e \<Rightarrow> ('k \<times> 'k) set"
  k_quiet :: "('k \<times> 'k) set"
  k_is_tool :: "'n \<Rightarrow> bool"
  k_stopped :: "'k \<Rightarrow> 'n \<Rightarrow> bool"
  k_tools :: "'k \<Rightarrow> 'n grants \<Rightarrow> bool"
  k_memory :: "'k \<Rightarrow> 'n grants \<Rightarrow> bool"
  k_access :: "'k \<Rightarrow> ('n \<Rightarrow> 'n \<Rightarrow> 'n) \<Rightarrow> bool"
  k_contents :: "'k \<Rightarrow> ('n \<Rightarrow> string) \<Rightarrow> bool"
  k_waiting :: "'k \<Rightarrow> ('n \<Rightarrow> waiting) \<Rightarrow> ('n \<Rightarrow> waiting) \<Rightarrow> bool"
  k_told :: "'k \<Rightarrow> 't \<Rightarrow> bool"

definition grants_of :: "('n \<Rightarrow> bool) \<Rightarrow> 'n grants \<Rightarrow> 'n grants" where
  "grants_of P g d k = (case g d k of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if P x then Some (x, r, b) else None)"

text \<open>
  The six parts of what a state shows. A domain that the core has stopped is stopped. The
  opposite need not hold, because a domain can also stop by itself.
\<close>

type_synonym ('k, 't, 'n) part = "'k \<Rightarrow> 'n shown \<Rightarrow> 't \<Rightarrow> bool"

definition stops_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "stops_part K k s t \<longleftrightarrow> (\<forall>d. \<not> s_running s d \<longrightarrow> k_stopped K k d)"

definition tools_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "tools_part K k s t \<longleftrightarrow> k_tools K k (grants_of (k_is_tool K) (s_grants s))"

definition memory_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "memory_part K k s t \<longleftrightarrow> k_memory K k (grants_of (\<lambda>x. \<not> k_is_tool K x) (s_grants s)) \<and> k_access K k (s_access s)"

definition contents_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "contents_part K k s t \<longleftrightarrow> k_contents K k (s_contents s)"

definition messages_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "messages_part K k s t \<longleftrightarrow> k_waiting K k (s_queue s) (s_inflight s)"

definition told_part :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "told_part K k s t \<longleftrightarrow> k_told K k t"

definition kernel_shows :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part" where
  "kernel_shows K k s t \<longleftrightarrow> stops_part K k s t \<and> tools_part K k s t \<and> memory_part K k s t \<and>
     contents_part K k s t \<and> messages_part K k s t \<and> told_part K k s t"

section \<open>The conditions on a kernel\<close>

text \<open>
  \<open>after_calls K part\<close>: from a state that shows \<open>s\<close>, each call that works leads to a state in which this part
  is as \<open>plat_effect\<close> says. \<open>between_calls K part\<close>: nobody else can change this part of a state. Each condition is
  about one part, so each can be proved without the others.
\<close>

definition after_calls :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part \<Rightarrow> bool" where
  "after_calls K part \<longleftrightarrow> (\<forall>c k k' s t. kernel_shows K k s t \<and> (k, k') \<in> k_does K c \<longrightarrow> part k' (plat_effect c s) t)"

definition between_calls :: "('k, 'n, 'e, 't) kernel \<Rightarrow> ('k, 't, 'n) part \<Rightarrow> bool" where
  "between_calls K part \<longleftrightarrow> (\<forall>k k' s t. kernel_shows K k s t \<and> ((k, k') \<in> k_quiet K \<or> (\<exists>e. (k, k') \<in> k_acts K e)) \<longrightarrow> part k' s t)"

definition stops_follow :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> bool" where
  "stops_follow K \<longleftrightarrow> after_calls K (stops_part K) \<and> between_calls K (stops_part K)"

definition tools_follow :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> bool" where
  "tools_follow K \<longleftrightarrow> after_calls K (tools_part K) \<and> between_calls K (tools_part K)"

definition memory_follows :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> bool" where
  "memory_follows K \<longleftrightarrow> after_calls K (memory_part K) \<and> between_calls K (memory_part K)"

text \<open>
  Domains and servers change the other three parts all the time. What they may do to them depends on the program, so
  that condition (\<open>programs_follow\<close>) is in \<open>Agentic_C_Kernel.thy\<close>.
\<close>

definition contents_follow :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> bool" where
  "contents_follow K \<longleftrightarrow> after_calls K (contents_part K)"

definition messages_follow :: "('k, 'n :: zero, 'e, 't) kernel \<Rightarrow> bool" where
  "messages_follow K \<longleftrightarrow> after_calls K (messages_part K) \<and> after_calls K (told_part K)"

text \<open>
  \<open>programs_follow\<close> in terms of what a state shows. A \<open>change\<close> is \<open>(s, t, s', t')\<close>: what is shown, and what the programs
  were told, before and after a step. \<open>may\<close> says which changes a domain or a server can make. If a step of the kernel is one in which a
  program makes the change, the kernel shows the change. Any other step between two calls shows none.
\<close>

type_synonym ('n, 't) change = "'n shown \<times> 't \<times> 'n shown \<times> 't"

definition changes_follow :: "('n shown \<Rightarrow> 'n shown \<Rightarrow> bool) \<Rightarrow> ('k, 'n, ('n, 't) change, 't) kernel \<Rightarrow> bool" where
  "changes_follow may K \<longleftrightarrow> (\<forall>k k' s t. kernel_shows K k s t \<longrightarrow>
     ((k, k') \<in> k_quiet K \<longrightarrow> contents_part K k' s t \<and> messages_part K k' s t \<and> told_part K k' s t) \<and>
     (\<forall>s' t'. may s s' \<and> (k, k') \<in> k_acts K (s, t, s', t') \<longrightarrow> contents_part K k' s' t' \<and> messages_part K k' s' t' \<and> told_part K k' s' t'))"

section \<open>Several calls\<close>

primrec k_runs :: "('k, 'n, 'e, 't) kernel \<Rightarrow> 'n plat_call list \<Rightarrow> ('k \<times> 'k) set" where
  "k_runs K [] = Id"
| "k_runs K (c # cs) = k_does K c O k_runs K cs"

lemma k_runs_append: "k_runs K (cs @ ds) = k_runs K cs O k_runs K ds"
  by (induction cs) auto

theorem calls_show:
  assumes "stops_follow K" "tools_follow K" "memory_follows K" "contents_follow K" "messages_follow K"
    and "kernel_shows K k s t" "(k, k') \<in> k_runs K cs"
  shows "kernel_shows K k' (fold plat_effect cs s) t"
  using assms(6,7)
proof (induction cs arbitrary: k s)
  case (Cons c cs)
  then obtain h where h: "(k, h) \<in> k_does K c" "(h, k') \<in> k_runs K cs" by auto
  have "part h (plat_effect c s) t" if "after_calls K part" for part
    using that Cons.prems(1) h(1) unfolding after_calls_def by blast
  then have "kernel_shows K h (plat_effect c s) t"
    using assms(1-5) unfolding kernel_shows_def stops_follow_def tools_follow_def memory_follows_def contents_follow_def messages_follow_def
    by blast
  then show ?case using Cons.IH[OF _ h(2)] by simp
qed simp

end

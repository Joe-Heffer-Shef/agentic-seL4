(*
 * A kernel that says nothing of the messages at some of its objects. The six conditions of THM-18
 * carry over to it. Agentic_Joined.thy uses it for the sanitisers.
 *)

theory Agentic_Set_Aside
  imports Agentic_seL4_Both_Sides.Agentic_Both_Sides
begin

section \<open>Messages that the core has no record of\<close>

text \<open>
  \<open>but_at Z s s'\<close>: the two agree on everything but the messages at the objects in \<open>Z\<close>. \<open>set_aside Z ker\<close> is
  the kernel \<open>ker\<close>. It shows \<open>s\<close> in each state in which \<open>ker\<close> shows such an \<open>s'\<close>. So nothing is said about the messages at \<open>Z\<close>, and
  they may come and go.
\<close>

definition but_at :: "'n set \<Rightarrow> 'n shown \<Rightarrow> 'n shown \<Rightarrow> bool" where
  "but_at Z s s' \<longleftrightarrow> (\<exists>q f. (\<forall>x. x \<notin> Z \<longrightarrow> q x = s_queue s x \<and> f x = s_inflight s x) \<and> s' = s\<lparr>s_queue := q, s_inflight := f\<rparr>)"

definition set_aside :: "'n set \<Rightarrow> ('k, 'n, ('n, 't) change, 't) kernel \<Rightarrow> ('k, 'n, ('n, 't) change, 't) kernel" where
  "set_aside Z ker = ker\<lparr>
     k_acts := \<lambda>(s, t, s', t'). \<Union>{k_acts ker (r, t, r', t') \<inter> {(k, k'). kernel_shows ker k r t} |r r'. but_at Z s r \<and> but_at Z s' r'},
     k_waiting := \<lambda>k q f. \<exists>q' f'. (\<forall>x. x \<notin> Z \<longrightarrow> q' x = q x \<and> f' x = f x) \<and> k_waiting ker k q' f'\<rparr>"

lemma but_at_same:
  assumes "but_at Z s s'"
  shows "s_running s' = s_running s" "s_grants s' = s_grants s" "s_access s' = s_access s" "s_contents s' = s_contents s"
    and "x \<notin> Z \<Longrightarrow> s_queue s' x = s_queue s x" and "x \<notin> Z \<Longrightarrow> s_inflight s' x = s_inflight s x"
  using assms unfolding but_at_def by auto

lemma but_atI:
  assumes "s_running s' = s_running s" "s_grants s' = s_grants s" "s_access s' = s_access s" "s_contents s' = s_contents s"
    and "\<And>x. x \<notin> Z \<Longrightarrow> s_queue s' x = s_queue s x \<and> s_inflight s' x = s_inflight s x"
  shows "but_at Z s s'"
  unfolding but_at_def by (rule exI[of _ "s_queue s'"], rule exI[of _ "s_inflight s'"]) (use assms in \<open>auto intro: shown.equality\<close>)

lemma but_at_refl [simp]: "but_at Z s s"
  by (rule but_atI) simp_all

lemma but_at_call:
  assumes "but_at Z s s'" shows "but_at Z (plat_effect c s) (plat_effect c s')"
  by (cases c; rule but_atI; simp add: but_at_same[OF assms] set_grant_def set_rights_def set_access_def; metis but_at_same(5,6)[OF assms])

text \<open>What it shows.\<close>

lemma set_aside_parts:
  "stops_part (set_aside Z ker) k s t = stops_part ker k s t" "tools_part (set_aside Z ker) k s t = tools_part ker k s t"
  "memory_part (set_aside Z ker) k s t = memory_part ker k s t" "contents_part (set_aside Z ker) k s t = contents_part ker k s t"
  "told_part (set_aside Z ker) k s t = told_part ker k s t"
  unfolding stops_part_def tools_part_def memory_part_def contents_part_def told_part_def set_aside_def by simp_all

lemma set_aside_messages: "messages_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> messages_part ker k s' t)"
proof -
  have "k_waiting (set_aside Z ker) k (s_queue s) (s_inflight s) \<longleftrightarrow>
      (\<exists>q f. (\<forall>x. x \<notin> Z \<longrightarrow> q x = s_queue s x \<and> f x = s_inflight s x) \<and> k_waiting ker k q f)" by (simp add: set_aside_def)
  also have "\<dots> \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> k_waiting ker k (s_queue s') (s_inflight s'))"
  proof
    assume "\<exists>q f. (\<forall>x. x \<notin> Z \<longrightarrow> q x = s_queue s x \<and> f x = s_inflight s x) \<and> k_waiting ker k q f"
    then obtain q f where q: "\<forall>x. x \<notin> Z \<longrightarrow> q x = s_queue s x \<and> f x = s_inflight s x" "k_waiting ker k q f" by blast
    let ?s = "s\<lparr>s_queue := q, s_inflight := f\<rparr>"
    have "but_at Z s ?s" unfolding but_at_def using q(1) by blast
    moreover have "k_waiting ker k (s_queue ?s) (s_inflight ?s)" using q(2) by simp
    ultimately show "\<exists>s'. but_at Z s s' \<and> k_waiting ker k (s_queue s') (s_inflight s')" by blast
  next
    assume "\<exists>s'. but_at Z s s' \<and> k_waiting ker k (s_queue s') (s_inflight s')"
    then obtain s' where s': "but_at Z s s'" "k_waiting ker k (s_queue s') (s_inflight s')" by blast
    show "\<exists>q f. (\<forall>x. x \<notin> Z \<longrightarrow> q x = s_queue s x \<and> f x = s_inflight s x) \<and> k_waiting ker k q f"
      by (rule exI[of _ "s_queue s'"], rule exI[of _ "s_inflight s'"]) (simp add: s'(2) but_at_same(5,6)[OF s'(1)])
  qed
  finally show ?thesis unfolding messages_part_def .
qed

lemma parts_but_at:
  assumes "but_at Z s s'"
  shows "stops_part ker k s' t = stops_part ker k s t" "tools_part ker k s' t = tools_part ker k s t"
    "memory_part ker k s' t = memory_part ker k s t" "contents_part ker k s' t = contents_part ker k s t"
    "told_part ker k s' t = told_part ker k s t"
  unfolding stops_part_def tools_part_def memory_part_def contents_part_def told_part_def but_at_same(1-4)[OF assms] by simp_all

theorem set_aside_shows: "kernel_shows (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> kernel_shows ker k s' t)"
  unfolding kernel_shows_def set_aside_parts set_aside_messages using parts_but_at[of Z s _ ker k t] by blast

lemma set_aside_fields:
  "k_does (set_aside Z ker) = k_does ker" "k_quiet (set_aside Z ker) = k_quiet ker" "k_is_tool (set_aside Z ker) = k_is_tool ker"
  "k_stopped (set_aside Z ker) = k_stopped ker"
  by (simp_all add: set_aside_def)

lemma set_aside_acts:
  "(k, k') \<in> k_acts (set_aside Z ker) (s, t, s', t') \<longleftrightarrow>
    (\<exists>r r'. but_at Z s r \<and> but_at Z s' r' \<and> kernel_shows ker k r t \<and> (k, k') \<in> k_acts ker (r, t, r', t'))"
  unfolding set_aside_def by auto

section \<open>The conditions carry over\<close>

lemma set_aside_after:
  assumes part: "\<And>k s t. part' k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> part k s' t)" and after: "after_calls ker part"
  shows "after_calls (set_aside Z ker) part'"
  unfolding after_calls_def set_aside_shows set_aside_fields part
proof (intro allI impI, elim conjE exE)
  fix c k k' s t s' assume a: "(k, k') \<in> k_does ker c" "but_at Z s s'" "kernel_shows ker k s' t"
  have "part k' (plat_effect c s') t" using after a(1,3) unfolding after_calls_def by blast
  then show "\<exists>r. but_at Z (plat_effect c s) r \<and> part k' r t" using but_at_call[OF a(2)] by blast
qed

lemma set_aside_between:
  assumes part: "\<And>k s t. part' k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> part k s' t)" and between: "between_calls ker part"
  shows "between_calls (set_aside Z ker) part'"
  unfolding between_calls_def set_aside_shows set_aside_fields part
proof (intro allI impI, elim conjE exE)
  fix k k' s t s' assume a: "(k, k') \<in> k_quiet ker \<or> (\<exists>e. (k, k') \<in> k_acts (set_aside Z ker) e)" "but_at Z s s'" "kernel_shows ker k s' t"
  have "(k, k') \<in> k_quiet ker \<or> (\<exists>e. (k, k') \<in> k_acts ker e)"
    using a(1) by (metis set_aside_acts surj_pair)
  then have "part k' s' t" using between a(3) unfolding between_calls_def by blast
  then show "\<exists>r. but_at Z s r \<and> part k' r t" using a(2) by blast
qed

theorem set_aside_follows:
  "stops_follow ker \<Longrightarrow> stops_follow (set_aside Z ker)" "tools_follow ker \<Longrightarrow> tools_follow (set_aside Z ker)"
  "memory_follows ker \<Longrightarrow> memory_follows (set_aside Z ker)" "contents_follow ker \<Longrightarrow> contents_follow (set_aside Z ker)"
  "messages_follow ker \<Longrightarrow> messages_follow (set_aside Z ker)"
proof -
  have p: "stops_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> stops_part ker k s' t)"
    "tools_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> tools_part ker k s' t)"
    "memory_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> memory_part ker k s' t)"
    "contents_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> contents_part ker k s' t)"
    "told_part (set_aside Z ker) k s t \<longleftrightarrow> (\<exists>s'. but_at Z s s' \<and> told_part ker k s' t)" for k s t
    unfolding set_aside_parts using parts_but_at[of Z s _ ker k t] but_at_refl[of Z s] by blast+
  show "stops_follow ker \<Longrightarrow> stops_follow (set_aside Z ker)" unfolding stops_follow_def by (elim conjE, intro conjI set_aside_after[OF p(1)] set_aside_between[OF p(1)])
  show "tools_follow ker \<Longrightarrow> tools_follow (set_aside Z ker)" unfolding tools_follow_def by (elim conjE, intro conjI set_aside_after[OF p(2)] set_aside_between[OF p(2)])
  show "memory_follows ker \<Longrightarrow> memory_follows (set_aside Z ker)" unfolding memory_follows_def by (elim conjE, intro conjI set_aside_after[OF p(3)] set_aside_between[OF p(3)])
  show "contents_follow ker \<Longrightarrow> contents_follow (set_aside Z ker)" unfolding contents_follow_def by (rule set_aside_after[OF p(4)])
  show "messages_follow ker \<Longrightarrow> messages_follow (set_aside Z ker)"
    unfolding messages_follow_def by (elim conjE, intro conjI set_aside_after[OF set_aside_messages] set_aside_after[OF p(5)])
qed

theorem set_aside_changes_follow:
  assumes "\<And>may. changes_follow may ker" shows "changes_follow may (set_aside Z ker)"
  unfolding changes_follow_def set_aside_shows set_aside_fields
proof (intro allI impI, elim exE conjE, intro conjI impI allI)
  note all = assms[of "\<lambda>_ _. True", unfolded changes_follow_def, rule_format]
  have ok: "contents_part (set_aside Z ker) k s t" "messages_part (set_aside Z ker) k s t" "told_part (set_aside Z ker) k s t"
    if "but_at Z s r" "contents_part ker k r t" "messages_part ker k r t" "told_part ker k r t" for k s r t
    using that parts_but_at[OF that(1), of ker k t] unfolding set_aside_parts set_aside_messages by blast+
  fix k k' s t r assume r: "but_at Z s r" "kernel_shows ker k r t"
  {
    assume "(k, k') \<in> k_quiet ker"
    then have "contents_part ker k' r t \<and> messages_part ker k' r t \<and> told_part ker k' r t" using all[OF r(2)] by blast
    then show "contents_part (set_aside Z ker) k' s t" "messages_part (set_aside Z ker) k' s t" "told_part (set_aside Z ker) k' s t"
      using ok[OF r(1)] by blast+
  }
  fix s' t' assume "may s s' \<and> (k, k') \<in> k_acts (set_aside Z ker) (s, t, s', t')"
  then obtain u u' where u: "but_at Z s' u'" "kernel_shows ker k u t" "(k, k') \<in> k_acts ker (u, t, u', t')" unfolding set_aside_acts by blast
  then have "contents_part ker k' u' t' \<and> messages_part ker k' u' t' \<and> told_part ker k' u' t'" using all[OF u(2)] by blast
  then show "contents_part (set_aside Z ker) k' s' t'" "messages_part (set_aside Z ker) k' s' t'" "told_part (set_aside Z ker) k' s' t'"
    using ok[OF u(1)] by blast+
qed

end

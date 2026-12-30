(*
 * What a domain in the C proof can do to buffers and messages, in the words that the proof about seL4
 * uses: domain_changes in Agentic_Kernel_View.thy. A domain makes no other change, and it can make each of these.
 *)

theory Agentic_C_Domains
  imports Agentic_C_Calls Agentic_C_Outside
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>What a domain can do, as the proof about seL4 sees it\<close>

text \<open>The rules of \<open>domain_changes\<close> for the domain with number \<open>pd\<close>, in the terms of the C code.\<close>

definition c_rules :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> 32 word \<Rightarrow> 32 word domain_rules" where
  "c_rules g cf m c pd = \<lparr>
     r_tool = \<lambda>ob. g_kind g (c_obj_name cf ob) = Some Tool,
     r_memory = \<lambda>ob. is_mem g (c_obj_name cf ob),
     r_writes = \<lambda>r. r AND 2 \<noteq> 0,
     r_calls = \<lambda>r. r AND 4 \<noteq> 0,
     r_slot = \<lambda>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd (c_mem c) m pd),
     r_number = unat\<rparr>"

lemma shown_after:
  "shown_of (c_plat (tells P a c)) = shown_of (c_plat c)"
  "shown_of (c_plat (acts_on x ds c)) = shown_of (c_plat c)"
  "shown_of (c_plat (on_plat f c)) = shown_of (f (c_plat c))"
  "shown_of (set_contents ob d ps) = (shown_of ps)\<lparr>s_contents := (s_contents (shown_of ps))(ob := d)\<rparr>"
  "shown_of (set_queue ob q ps) = (shown_of ps)\<lparr>s_queue := (s_queue (shown_of ps))(ob := q)\<rparr>"
  "shown_of (set_inflight ob q ps) = (shown_of ps)\<lparr>s_inflight := (s_inflight (shown_of ps))(ob := q)\<rparr>"
  by (simp_all add: tells_def acts_on_def on_plat_def shown_of_def set_contents_def set_queue_def set_inflight_def)

lemma c_slot_grant:
  assumes "c_slot cf m c p k = Some (ob, r, b)"
  obtains pd where "c_pd cf m c p = Some pd" "s_grants (shown_of (c_plat c)) pd (of_nat k) = Some (ob, r, b)" "r_slot (c_rules g cf m c pd) (of_nat k)"
proof -
  obtain pd where pd: "c_pd cf m c p = Some pd" using assms unfolding c_slot_def by (cases "c_pd cf m c p") simp_all
  let ?n = "slots_C (get_c_pd (c_mem c) m pd)"
  have k: "1 \<le> k" "k \<le> unat ?n" "plat_caps (c_plat c) pd (of_nat k) = Some (ob, r, b)"
    using assms pd unfolding c_slot_def by (auto split: if_split_asm)
  have "1 \<le> (of_nat k :: 32 word)" "of_nat k \<le> ?n"
    using k(1,2) unat_lt2p[of ?n] by (simp_all add: word_le_nat_alt unat_of_nat)
  then show ?thesis using that[OF pd] k(3) by (simp add: shown_of_def c_rules_def)
qed

text \<open>In the C proof, a domain makes only such changes, and only while it runs.\<close>

theorem c_domain_changes:
  assumes "c_outside g cf m prog (Go p) c c'"
  shows "shown_of (c_plat c') = shown_of (c_plat c)
    \<or> (\<exists>pd. c_pd cf m c p = Some pd \<and> c_runs cf m c p \<and> domain_changes (c_rules g cf m c pd) pd p (shown_of (c_plat c)) (shown_of (c_plat c')))"
proof (cases "c_pd cf m c p \<noteq> None \<and> \<not> c_runs cf m c p")
  case True
  then show ?thesis using assms by (simp add: c_outside_def)
next
  case False
  define a where "a = prog p (c_seen c p) (c_taint cf m c p) (c_caps cf m c p)"
  have c': "c' = dom_does g cf m p a c" using assms unfolding c_outside_def sys_event.case if_not_P[OF False] a_def .
  have runs: "c_runs cf m c p" if "c_pd cf m c p = Some pd" for pd using False that by simp
  show ?thesis
  proof (cases "\<exists>k. (\<exists>d. a = DWrite k d) \<or> (\<exists>d h. a = DCall k d h)")
    case False
    then show ?thesis unfolding c' by (cases a) (auto simp: shown_after split: option.split)
  next
    case True
    then obtain k where k: "(\<exists>d. a = DWrite k d) \<or> (\<exists>d h. a = DCall k d h)" by blast
    show ?thesis
    proof (cases "c_slot cf m c p k")
      case None
      then show ?thesis using k unfolding c' by (auto simp: shown_after)
    next
      case (Some s)
      obtain ob r b where s: "c_slot cf m c p k = Some (ob, r, b)" using Some by (cases s) simp
      obtain pd where pd: "c_pd cf m c p = Some pd" and grant: "s_grants (shown_of (c_plat c)) pd (of_nat k) = Some (ob, r, b)"
        and slot: "r_slot (c_rules g cf m c pd) (of_nat k)" by (rule c_slot_grant[OF s])
      note use = domain_writes[OF grant slot] domain_sends[OF grant slot] domain_calls[OF grant slot]
      have "shown_of (c_plat c') = shown_of (c_plat c) \<or> domain_changes (c_rules g cf m c pd) pd p (shown_of (c_plat c)) (shown_of (c_plat c'))"
        using k
      proof (elim disjE exE)
        fix d assume a: "a = DWrite k d"
        show ?thesis using use(1)[of p d] use(2)[of p d] unfolding c' a
          by (auto simp: s shown_after c_rules_def Write_in_bits_to_rights shown_of_def[THEN arg_cong[where f = s_queue]])
      next
        fix d h assume a: "a = DCall k d h"
        show ?thesis using use(3)[of p d] unfolding c' a
          by (auto simp: s shown_after c_rules_def Call_in_bits_to_rights Let_def shown_of_def[THEN arg_cong[where f = s_inflight]] split: option.split)
      qed
      then show ?thesis using pd runs[OF pd] by blast
    qed
  qed
qed

text \<open>It can make each of them: for every change there is a program whose next action makes it. So the C proof covers all that \<open>domain_changes\<close> allows.\<close>

theorem c_domain_can:
  assumes pd: "c_pd cf m c p = Some pd" "c_runs cf m c p" and change: "domain_changes (c_rules g cf m c pd) pd p (shown_of (c_plat c)) s'"
  shows "\<exists>a c'. c_outside g cf m (\<lambda>_ _ _ _. a) (Go p) c c' \<and> shown_of (c_plat c') = s'"
proof -
  have "\<exists>a. shown_of (c_plat (dom_does g cf m p a c)) = s'"
    using change
  proof cases
    case domain_nothing
    then show ?thesis by (intro exI[of _ DIdle]) simp
  next
    case (domain_writes k x r b t)
    have "c_slot cf m c p (unat k) = Some (x, r, b)"
      using domain_writes(2,3) by (simp add: c_slot_def pd c_rules_def shown_of_def word_le_nat_alt)
    then show ?thesis using domain_writes by (intro exI[of _ "DWrite (unat k) t"]) (simp add: c_rules_def Write_in_bits_to_rights shown_after)
  next
    case (domain_sends k x r b t)
    have "c_slot cf m c p (unat k) = Some (x, r, b)"
      using domain_sends(2,3) by (simp add: c_slot_def pd c_rules_def shown_of_def word_le_nat_alt)
    moreover have "\<not> is_mem g (c_obj_name cf x)" using domain_sends(4) by (simp add: c_rules_def is_mem_def)
    ultimately show ?thesis using domain_sends
      by (intro exI[of _ "DWrite (unat k) t"]) (simp add: c_rules_def Write_in_bits_to_rights shown_after, simp add: shown_of_def)
  next
    case (domain_calls k x r b t)
    have "c_slot cf m c p (unat k) = Some (x, r, b)"
      using domain_calls(2,3) by (simp add: c_slot_def pd c_rules_def shown_of_def word_le_nat_alt)
    then show ?thesis using domain_calls
      by (intro exI[of _ "DCall (unat k) t True"]) (simp add: c_rules_def Call_in_bits_to_rights shown_after Let_def, simp add: shown_of_def)
  qed
  then show ?thesis using pd(2) by (auto simp: c_outside_def)
qed

end

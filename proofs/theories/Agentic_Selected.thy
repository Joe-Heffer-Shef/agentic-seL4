(*
 * THM-15: a badge that selects a buffer works only for a domain that has the buffer.
 * Mint, declassify and transfer check this when they issue the badge, and a domain that
 * loses the buffer is cut off from its server.
 *)

theory Agentic_Selected
  imports Agentic_Preservation
begin

section \<open>What stays the same between two states\<close>

text \<open>The parts of an object that are fixed when it is registered.\<close>

definition role :: "obj_state \<Rightarrow> obj_kind \<times> pd_id option \<times> badge set" where
  "role ob \<equiv> (o_kind ob, o_server ob, o_selected_by ob)"

definition same_roles :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "same_roles s t \<equiv> \<forall>x. map_option role (m_objects t x) = map_option role (m_objects s x)"

text \<open>Domain \<open>h\<close> can use an endpoint \<open>x\<close> with badge \<open>b\<close>.\<close>

definition can_use :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> badge option \<Rightarrow> bool" where
  "can_use s h x b \<equiv> \<exists>cid c. m_caps s cid = Some c \<and> c_holder c = h \<and> c_obj c = x \<and> c_badge c = b \<and>
    (Write \<in> c_rights c \<or> Call \<in> c_rights c)"

text \<open>Only the uses in \<open>N\<close> are new in \<open>t\<close>.\<close>

definition new_uses :: "(pd_id \<times> obj_id \<times> badge option) set \<Rightarrow> monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "new_uses N s t \<equiv> same_roles s t \<and> (\<forall>h x b. can_use t h x b \<longrightarrow> can_use s h x b \<or> (h, x, b) \<in> N)"

lemma same_roles_refl: "m_objects t = m_objects s \<Longrightarrow> same_roles s t"
  by (simp add: same_roles_def)

lemma same_roles_trans: "same_roles s t \<Longrightarrow> same_roles t u \<Longrightarrow> same_roles s u"
  by (simp add: same_roles_def)

lemma same_roles_back:
  assumes "same_roles s t" "m_objects t x = Some ob'"
  obtains ob where "m_objects s x = Some ob" "role ob = role ob'"
proof -
  have "map_option role (m_objects s x) = Some (role ob')" using assms by (metis same_roles_def option.map(2))
  then show thesis using that by auto
qed

lemma uses_trans: "new_uses N s t \<Longrightarrow> new_uses N t u \<Longrightarrow> new_uses N s u"
  unfolding new_uses_def using same_roles_trans by blast

lemma uses_same: "m_caps t = m_caps s \<Longrightarrow> same_roles s t \<Longrightarrow> new_uses N s t"
  unfolding new_uses_def can_use_def by simp

lemma uses_fewer:
  assumes "\<And>cid c'. m_caps t cid = Some c' \<Longrightarrow> \<exists>cid c. m_caps s cid = Some c \<and> c_holder c' = c_holder c \<and>
      c_obj c' = c_obj c \<and> c_badge c' = c_badge c \<and> c_rights c' \<subseteq> c_rights c"
    and "same_roles s t"
  shows "new_uses N s t"
  unfolding new_uses_def can_use_def using assms by (metis subsetD)

section \<open>New uses of each action\<close>

lemma uses_ensure: "new_uses N s (ensure_pd p s)"
  by (rule uses_same) (simp_all add: same_roles_refl)

lemma uses_badge: "new_uses N s (use_badge x b s)"
proof (rule uses_same)
  show "m_caps (use_badge x b s) = m_caps s" by (simp add: use_badge_def split: option.split)
  show "same_roles s (use_badge x b s)"
    by (simp add: use_badge_def same_roles_def role_def split: option.split)
qed

lemma uses_change: "new_uses N s (change_client x h s)"
proof (cases "m_objects s x")
  case (Some ob)
  show ?thesis
  proof (rule uses_fewer)
    show "same_roles s (change_client x h s)"
      using Some by (simp add: change_client_def Let_def same_roles_def role_def)
  qed (use Some in \<open>fastforce simp: change_client_def Let_def split: if_splits\<close>)
qed (simp add: change_client_def uses_same same_roles_refl)

lemma uses_reshape: "reshape s t \<Longrightarrow> new_uses N s t"
  by (rule uses_same) (auto simp: reshape_def shape_def same_roles_def role_def)

lemma uses_settled:
  assumes "settled s t"
  shows "new_uses N s t"
proof (rule uses_fewer)
  show "same_roles s t"
    unfolding same_roles_def
  proof
    fix x show "map_option role (m_objects t x) = map_option role (m_objects s x)"
      using settledD(2)[OF assms] unfolding objs_sim_def
      by (cases "m_objects s x"; cases "m_objects t x") (auto simp: sim_def role_def dest!: spec[of _ x])
  qed
  show "\<exists>cid c. m_caps s cid = Some c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
      c_badge c' = c_badge c \<and> c_rights c' \<subseteq> c_rights c" if "m_caps t cid = Some c'" for cid c'
    using caps_fewerD[OF settledD(3)[OF assms] that] unfolding fewer_def by metis
qed

lemma uses_new_cap: "new_uses {(h, x, b)} s (snd (new_cap h x rs b pid s))"
proof -
  have "m_caps (use_slot h u) = m_caps u" "m_objects (use_slot h u) = m_objects u" for u
    by (simp_all add: use_slot_def split: option.split)
  then show ?thesis
    by (auto simp: new_uses_def can_use_def new_cap_def Let_def same_roles_refl split: if_split_asm)
qed

lemma uses_issue: "new_uses {(h, x, b)} s (issue h x rs b pid s)"
proof -
  have "new_uses {(h, x, b)} u (map_buffer_if_rw h x rs u)" for u
  proof (rule uses_same)
    show "m_caps (map_buffer_if_rw h x rs u) = m_caps u"
      by (simp add: map_buffer_if_rw_def split: option.split)
    show "same_roles u (map_buffer_if_rw h x rs u)"
      by (simp add: map_buffer_if_rw_def same_roles_def role_def split: option.split)
  qed
  then show ?thesis unfolding issue_def using uses_trans[OF uses_new_cap] by blast
qed

lemma cleanup_same_roles: "same_roles s (cleanup_one c r s)"
  by (simp add: cleanup_one_def Let_def same_roles_def role_def split: option.split)

lemma uses_taint: "new_uses N s (do_taint p l s)"
proof -
  have cut: "new_uses N u (cut_cap c u)" if c: "m_caps u cid = Some c" for c cid u
  proof (rule uses_fewer)
    show "same_roles u (cut_cap c u)"
      unfolding cut_cap_def Let_def by (rule same_roles_trans[OF same_roles_refl cleanup_same_roles]) simp
    show "\<exists>cid c. m_caps u cid = Some c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
        c_badge c' = c_badge c \<and> c_rights c' \<subseteq> c_rights c" if "m_caps (cut_cap c u) i = Some c'" for i c'
    proof (cases "i = c_id c")
      case True
      then have "c' = c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"
        using that by (simp add: cut_cap_def Let_def)
      then show ?thesis using c by (intro exI[of _ cid] exI[of _ c]) auto
    next
      case False
      then have "m_caps u i = Some c'" using that by (simp add: cut_cap_def Let_def)
      then show ?thesis by blast
    qed
  qed
  have refl: "new_uses N u u" for u by (simp add: uses_same same_roles_refl)
  have one: "new_uses N u (taint_cut_one p k i u)" for k i u
    using cut refl by (auto simp: taint_cut_one_def split: option.split)
  have cuts: "new_uses N u (fold (taint_cut_one p k) is u)" for k "is" u
  proof (induction "is" arbitrary: u)
    case (Cons i "is")
    then show ?case using uses_trans[OF one Cons.IH] by simp
  qed (simp add: refl)
  have pds: "new_uses N u (u\<lparr>m_pds := q\<rparr>)" for u q by (simp add: uses_same same_roles_refl)
  have "new_uses N (ensure_pd p s) (do_taint p l s)" if "p \<noteq> monitor_pd"
    using that uses_trans[OF pds cuts] refl by (auto simp: do_taint_def Let_def split: option.split)
  then show ?thesis using uses_trans[OF uses_ensure] refl by (cases "p = monitor_pd") (auto simp: do_taint_def)
qed

lemma uses_reply: "new_uses N s (reply_taints l calls s)"
proof (induction calls arbitrary: s)
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  let ?t = "if m_pds s p \<noteq> None then do_taint p l s else s"
  have "new_uses N s ?t" using uses_taint by (simp add: uses_same same_roles_refl)
  then show ?case using uses_trans[OF _ Cons.IH[of ?t]] unfolding a by (simp add: reply_taints_def)
qed (simp add: reply_taints_def uses_same same_roles_refl)

text \<open>An endpoint that a badge is new for passed \<open>has_selected\<close> in the state before the action.\<close>

definition checked :: "monitor_state \<Rightarrow> (pd_id \<times> obj_id \<times> badge option) set" where
  "checked s \<equiv> {(h, x, b). \<forall>ob. m_objects s x = Some ob \<longrightarrow> has_selected s h ob b}"

lemma uses_mono: "new_uses N s t \<Longrightarrow> N \<subseteq> M \<Longrightarrow> new_uses M s t"
  unfolding new_uses_def by blast

lemma raw_uses:
  assumes core: "core_inv s" and st: "raw_step s a s'"
  shows "new_uses (checked s) s s'"
proof (cases a)
  case (OpGrant r h x rs)
  have none: "(h, x, None) \<in> checked s" by (simp add: checked_def has_selected_def split: option.split)
  show ?thesis using st[unfolded OpGrant]
  proof (rule grant_form)
    fix ob orig pd s1
    assume s1: "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
        then change_client x h (ensure_pd h s) else ensure_pd h s)"
      and s': "s' = s1 \<or> (Write \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
        (s' = issue h x rs None orig s1 \<or> s' = do_taint h (o_label ob) (issue h x rs None orig s1))"
    have one: "new_uses (checked s) s s1" unfolding s1 using uses_ensure uses_trans[OF uses_ensure uses_change] by simp
    have two: "new_uses (checked s) s1 (issue h x rs None orig s1)"
      by (rule uses_mono[OF uses_issue]) (use none in simp)
    show ?thesis using s' one uses_trans[OF one two] uses_trans[OF uses_trans[OF one two] uses_taint] by blast
  qed
next
  case (OpMint r h x rs b)
  show ?thesis using st[unfolded OpMint]
  proof (rule mint_form)
    fix ob orig pd s1
    assume ob: "m_objects s x = Some ob" and s1: "s1 = use_badge x b (ensure_pd h s)"
      and s': "s' = s1 \<or> has_selected s h ob (Some b) \<and> (Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
        (s' = snd (new_cap h x rs (Some b) orig s1) \<or>
         s' = do_taint h (o_label ob) (snd (new_cap h x rs (Some b) orig s1)))"
    have one: "new_uses (checked s) s s1" unfolding s1 by (rule uses_trans[OF uses_ensure uses_badge])
    show ?thesis
    proof (cases "s' = s1")
      case False
      then have "(h, x, Some b) \<in> checked s" using s' ob by (simp add: checked_def)
      then have two: "new_uses (checked s) s1 (snd (new_cap h x rs (Some b) orig s1))"
        by (intro uses_mono[OF uses_new_cap]) simp
      show ?thesis using False s' uses_trans[OF one two] uses_trans[OF uses_trans[OF one two] uses_taint] by blast
    qed (use one in simp)
  qed
next
  case (OpNarrow r i rs)
  then show ?thesis using uses_settled[OF narrow_settled[OF core]] st by blast
next
  case (OpRevoke r i)
  then show ?thesis using uses_settled[OF revoke_settled[OF core]] st by blast
next
  case (OpDeclassify r h x b)
  show ?thesis using st[unfolded OpDeclassify]
  proof (rule declassify_form)
    fix ob orig
    let ?s1 = "use_badge x b (ensure_pd h s)"
    assume ob: "m_objects s x = Some ob" and s': "s' = ?s1 \<or> has_selected s h ob (Some b) \<and>
      s' = snd (new_cap h x {Call} (Some b) orig ?s1)"
    have one: "new_uses (checked s) s ?s1" by (rule uses_trans[OF uses_ensure uses_badge])
    show ?thesis
    proof (cases "s' = ?s1")
      case False
      then have "(h, x, Some b) \<in> checked s" using s' ob by (simp add: checked_def)
      then have "new_uses (checked s) ?s1 (snd (new_cap h x {Call} (Some b) orig ?s1))"
        by (intro uses_mono[OF uses_new_cap]) simp
      then show ?thesis using False s' uses_trans[OF one] by blast
    qed (use one in simp)
  qed
next
  case (ActCopy h i opt)
  show ?thesis using st[unfolded ActCopy]
  proof (rule copy_form)
    fix c rs
    assume c: "m_caps s i = Some c" "c_holder c = h" "rs \<subseteq> c_rights c"
      and s': "s' = snd (new_cap h (c_obj c) rs (c_badge c) i s)"
    have slot: "m_caps (use_slot h u) = m_caps u" "m_objects (use_slot h u) = m_objects u" for u
      by (simp_all add: use_slot_def split: option.split)
    show ?thesis
    proof (rule uses_fewer)
      show "same_roles s s'" unfolding s' by (rule same_roles_refl) (simp add: new_cap_def Let_def slot)
      show "\<exists>cid c. m_caps s cid = Some c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
          c_badge c' = c_badge c \<and> c_rights c' \<subseteq> c_rights c" if "m_caps s' j = Some c'" for j c'
      proof (cases "j = m_next_id s")
        case True
        then have "c_holder c' = h" "c_obj c' = c_obj c" "c_badge c' = c_badge c" "c_rights c' = rs"
          using that unfolding s' by (auto simp: new_cap_def Let_def slot)
        then show ?thesis using c by (intro exI[of _ i] exI[of _ c]) simp
      next
        case False
        then have "m_caps s j = Some c'" using that unfolding s' by (simp add: new_cap_def Let_def slot)
        then show ?thesis by blast
      qed
    qed
  qed
next
  case (ActTransfer h i via q)
  show ?thesis using st[unfolded ActTransfer]
  proof (rule transfer_form)
    fix c ob pd s1
    assume ob: "m_objects s (c_obj c) = Some ob" and s1: "s1 = ensure_pd q s"
      and s': "s' = s1 \<or> (Write \<in> c_rights c \<or> Call \<in> c_rights c \<longrightarrow> admits ob (p_taint pd)) \<and>
        buffer_open_to ob q (c_rights c) \<and> has_selected s q ob (c_badge c) \<and>
        (s' = issue q (c_obj c) (c_rights c) (c_badge c) i s1 \<or>
         s' = do_taint q (o_label ob) (issue q (c_obj c) (c_rights c) (c_badge c) i s1))"
    have one: "new_uses (checked s) s s1" unfolding s1 by (rule uses_ensure)
    show ?thesis
    proof (cases "s' = s1")
      case False
      then have "(q, c_obj c, c_badge c) \<in> checked s" using s' ob by (simp add: checked_def)
      then have two: "new_uses (checked s) s1 (issue q (c_obj c) (c_rights c) (c_badge c) i s1)"
        by (intro uses_mono[OF uses_issue]) simp
      show ?thesis using False s' uses_trans[OF one two] uses_trans[OF uses_trans[OF one two] uses_taint] by blast
    qed (use one in simp)
  qed
next
  case (OpTaint r h l)
  show ?thesis using taint_form[OF st[unfolded OpTaint]] uses_taint by simp
next
  case (ActRead h i)
  show ?thesis using read_form[OF st[unfolded ActRead]] uses_taint by auto
next
  case (ActWrite h i d)
  show ?thesis using write_form[OF st[unfolded ActWrite]] by (rule uses_reshape)
next
  case (ActCall h i d hold)
  show ?thesis using call_form[OF st[unfolded ActCall]] uses_reshape uses_trans[OF uses_reshape uses_taint] by blast
next
  case (ActSend h i d)
  show ?thesis using send_form[OF st[unfolded ActSend]] by (rule uses_reshape)
next
  case (SrvProcess x)
  show ?thesis using process_form[OF st[unfolded SrvProcess]] by (rule uses_reshape)
next
  case (SrvReply x)
  show ?thesis using reply_form[OF st[unfolded SrvReply]] uses_trans[OF uses_reshape uses_reply] by blast
next
  case (SrvAnswer x b)
  show ?thesis using answer_form[OF st[unfolded SrvAnswer]] uses_trans[OF uses_reshape uses_reply] by blast
next
  case (SrvAccept x b)
  show ?thesis using accept_form[OF st[unfolded SrvAccept]] by (rule uses_reshape)
next
  case (SrvFill x y d)
  show ?thesis using fill_form[OF st[unfolded SrvFill]] by (rule uses_reshape)
qed

section \<open>The invariant\<close>

lemma selected_heldI:
  assumes core: "core_inv s"
    and rw: "\<And>h x b ob srv y bf. \<lbrakk> can_use s h x (Some b); h \<noteq> monitor_pd; h \<noteq> srv; m_objects s x = Some ob;
      o_kind ob \<in> {Tool, Sanitiser}; o_server ob = Some srv; m_objects s y = Some bf; o_kind bf = Buffer;
      o_server bf = Some srv; b \<in> o_selected_by bf \<rbrakk> \<Longrightarrow> has_rw_cap s h y"
  shows "inv_selected_held s"
  unfolding inv_selected_held_def
proof (intro allI impI, elim conjE)
  fix cid c b ob srv y bf
  assume a: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    "c_badge c = Some b" "m_objects s (c_obj c) = Some ob" "o_kind ob = Tool \<or> o_kind ob = Sanitiser"
    "o_server ob = Some srv" "c_holder c \<noteq> srv" "m_objects s y = Some bf" "o_kind bf = Buffer"
    "o_server bf = Some srv" "b \<in> o_selected_by bf"
  have "can_use s (c_holder c) (c_obj c) (Some b)" using a(1,3,4) unfolding can_use_def by blast
  then have "has_rw_cap s (c_holder c) y" using rw a by blast
  then show "c_holder c \<in> o_mapped bf"
    using base_invD(6)[OF core_base[OF core]] a(2,9,10) unfolding inv_holder_mapped_def by blast
qed

lemma mapped_client:
  assumes "core_inv s" "m_objects s y = Some bf" "o_kind bf = Buffer"
    and "h \<in> o_mapped bf" "h \<noteq> monitor_pd" "o_server bf \<noteq> Some h"
  shows "has_rw_cap s h y"
proof -
  have "h \<notin> server_set bf" using assms(6) by (auto simp: server_set_def split: option.split_asm)
  then show ?thesis
    using base_invD(5)[OF core_base[OF assms(1)]] assms(2-5) unfolding inv_buffer_mapped_def by blast
qed

lemma selected_heldD:
  assumes core: "core_inv s" and inv: "inv_selected_held s"
    and a: "can_use s h x (Some b)" "h \<noteq> monitor_pd" "h \<noteq> srv" "m_objects s x = Some ob"
      "o_kind ob \<in> {Tool, Sanitiser}" "o_server ob = Some srv"
      "m_objects s y = Some bf" "o_kind bf = Buffer" "o_server bf = Some srv" "b \<in> o_selected_by bf"
  shows "has_rw_cap s h y"
proof -
  have "h \<in> o_mapped bf" using inv a unfolding inv_selected_held_def can_use_def by blast
  then show ?thesis using mapped_client[OF core a(7,8)] a(2,3,9) by simp
qed

lemma checked_held:
  assumes core: "core_inv s" and a: "(h, x, Some b) \<in> checked s" "h \<noteq> monitor_pd" "h \<noteq> srv" "m_objects s x = Some ob"
      "o_server ob = Some srv" "m_objects s y = Some bf" "o_kind bf = Buffer" "o_server bf = Some srv" "b \<in> o_selected_by bf"
  shows "has_rw_cap s h y"
proof -
  have "has_selected s h ob (Some b)" using a(1,4) by (simp add: checked_def)
  then have "\<forall>y bf. m_objects s y = Some bf \<longrightarrow>
      o_kind bf = Buffer \<and> o_server bf = Some srv \<and> b \<in> o_selected_by bf \<longrightarrow> h \<in> o_mapped bf"
    using a(3,5) by (simp add: has_selected_def every_object[OF core_wf[OF core],
      where P = "\<lambda>_ ob. o_kind ob = Buffer \<and> o_server ob = Some srv \<and> b \<in> o_selected_by ob \<longrightarrow> h \<in> o_mapped ob"])
  then have "h \<in> o_mapped bf" using a(6-9) by blast
  then show ?thesis using mapped_client[OF core a(6,7)] a(2,3,8) by simp
qed

lemma step_selected:
  assumes core: "core_inv s" and inv: "inv_selected_held s" and st: "step s a s'"
  shows "inv_selected_held s'"
proof -
  obtain t where t: "raw_step s a t" and s': "s' = leave_servers s t" using st unfolding step_raw by blast
  note core_t = raw_core[OF core t] and core' = step_core[OF core st]
  have uses: "new_uses (checked s) s t" by (rule raw_uses[OF core t])
  have roles: "same_roles s t" "same_roles t s'"
    using uses uses_settled[OF leave_settled[OF core_t], of "{}" s] unfolding new_uses_def s' by blast+
  have bs: "bounded s" "bounded t" "bounded s'" using wf_bounded core_wf core core_t core' by blast+
  show ?thesis
  proof (rule selected_heldI[OF core'])
    fix h x b ob srv y bf
    assume use: "can_use s' h x (Some b)" and h: "h \<noteq> monitor_pd" "h \<noteq> srv"
      and ob: "m_objects s' x = Some ob" "o_kind ob \<in> {Tool, Sanitiser}" "o_server ob = Some srv"
      and bf: "m_objects s' y = Some bf" "o_kind bf = Buffer" "o_server bf = Some srv" "b \<in> o_selected_by bf"
    obtain ob1 where ob1: "m_objects t x = Some ob1" "role ob1 = role ob" using same_roles_back[OF roles(2) ob(1)] .
    obtain ob0 where ob0: "m_objects s x = Some ob0" "role ob0 = role ob1" using same_roles_back[OF roles(1) ob1(1)] .
    obtain bf1 where bf1: "m_objects t y = Some bf1" "role bf1 = role bf" using same_roles_back[OF roles(2) bf(1)] .
    obtain bf0 where bf0: "m_objects s y = Some bf0" "role bf0 = role bf1" using same_roles_back[OF roles(1) bf1(1)] .
    have ob': "o_kind ob0 \<in> {Tool, Sanitiser}" "o_server ob0 = Some srv" "o_kind ob1 \<in> {Tool, Sanitiser}" "o_server ob1 = Some srv"
      using ob(2,3) ob1(2) ob0(2) by (simp_all add: role_def)
    have bf': "o_kind bf0 = Buffer" "o_server bf0 = Some srv" "b \<in> o_selected_by bf0" "o_kind bf1 = Buffer"
      using bf(2-4) bf1(2) bf0(2) by (simp_all add: role_def)
    obtain cid c where c: "m_caps t cid = Some c" "c_holder c = h" "c_obj c = x" "c_badge c = Some b"
      "Write \<in> c_rights c \<or> Call \<in> c_rights c" "\<not> cut_off s t c"
    proof -
      obtain cid c' where c': "m_caps s' cid = Some c'" "c_holder c' = h" "c_obj c' = x" "c_badge c' = Some b"
        "Write \<in> c_rights c' \<or> Call \<in> c_rights c'" using use unfolding can_use_def by blast
      then obtain c where c: "m_caps t cid = Some c" "c' = cut_client s t c" unfolding s' leave_caps by blast
      then have "\<not> cut_off s t c" using c'(5) by (auto simp: cut_client_def)
      then show thesis using that[of cid c] c c' by (simp add: cut_client_def)
    qed
    have "can_use t h x (Some b)" using c unfolding can_use_def by blast
    then have "can_use s h x (Some b) \<or> (h, x, Some b) \<in> checked s" using uses unfolding new_uses_def by blast
    then have before: "has_rw_cap s h y"
    proof
      assume "can_use s h x (Some b)"
      then show ?thesis by (rule selected_heldD[OF core inv _ h ob0(1) ob'(1,2) bf0(1) bf'(1-3)])
    next
      assume "(h, x, Some b) \<in> checked s"
      then show ?thesis by (rule checked_held[OF core _ h ob0(1) ob'(2) bf0(1) bf'(1-3)])
    qed
    have "\<not> lost_buffer s t h srv"
      using c(2,3,6) ob1(1) ob'(3,4) by (auto simp: cut_off_def)
    moreover have "\<exists>d \<in> set (live_caps s). c_holder d = h \<and> (Read \<in> c_rights d \<or> Write \<in> c_rights d) \<and> c_obj d = y"
      using before unfolding has_rw_cap_def by blast
    ultimately have "has_rw_cap t h y"
      using h bf0(1) bf'(1,2) unfolding lost_buffer_def by fastforce
    then obtain j d where d: "m_caps t j = Some d" "c_holder d = h" "c_obj d = y" "Read \<in> c_rights d \<or> Write \<in> c_rights d"
      unfolding has_rw_cap_iff[OF bs(2)] by blast
    have "\<not> cut_off s t d" using d(3) bf1(1) bf'(4) by (simp add: cut_off_def)
    then have "m_caps s' j = Some d" using d(1) unfolding s' leave_caps by (simp add: cut_client_def)
    then show "has_rw_cap s' h y" using d unfolding has_rw_cap_iff[OF bs(3)] by blast
  qed
qed

lemma booted_monitor_only: "booted s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd"
proof (induction arbitrary: cid c rule: booted.induct)
  case (booted_add s ob s')
  then show ?case
    by (auto simp: add_object_def Let_def use_slot_def ensure_pd_def split: option.splits if_splits)
qed (simp add: init_state_def)

theorem selected_buffers_held:
  assumes "reachable s"
  shows "inv_selected_held s"
proof -
  obtain s0 where s0: "booted s0" "steps s0 s" using assms unfolding reachable_def by blast
  have "inv_selected_held s0" unfolding inv_selected_held_def using booted_monitor_only[OF s0(1)] by blast
  with s0(2) booted_core[OF s0(1)] have "core_inv s \<and> inv_selected_held s"
    by (induction rule: rtranclp_induct) (auto intro: step_core step_selected)
  then show ?thesis by blast
qed

section \<open>Non-vacuity witness\<close>

text \<open>A domain gets a tool's buffer, and then a badge that selects it.\<close>

definition w_buffer :: obj_state where
  "w_buffer \<equiv> a_store\<lparr>o_name := ''buf'', o_kind := Buffer, o_server := Some ''srv'', o_selected_by := {7}\<rparr>"

definition w_tool :: obj_state where
  "w_tool \<equiv> a_tool\<lparr>o_server := Some ''srv''\<rparr>"

definition w0 :: monitor_state where
  "w0 \<equiv> the (add_object w_tool (the (add_object w_buffer init_state)))"

definition w1 :: monitor_state where
  "w1 \<equiv> snd (the (exec_action (OpGrant monitor_pd ''p'' ''buf'' {Read, Write}) w0))"

definition w2 :: monitor_state where
  "w2 \<equiv> snd (the (exec_action (OpMint monitor_pd ''p'' ''tool'' {Call} 7) w1))"

lemma exec_snd: "exec_action a s \<noteq> None \<Longrightarrow> exec_action a s = Some (fst (the (exec_action a s)), snd (the (exec_action a s)))"
  by auto

lemma w2_reachable: "reachable w2"
proof -
  have b: "add_object w_buffer init_state \<noteq> None" "add_object w_tool (the (add_object w_buffer init_state)) \<noteq> None"
    by (simp_all add: add_object_def w_buffer_def w_tool_def a_tool_def a_store_def init_state_def Let_def
        ensure_pd_def use_slot_def monitor_pd_def)
  have "booted w0" unfolding w0_def
    using booted_add[OF booted_add[OF booted_init]] b by (metis option.collapse)
  then have "reachable w0" unfolding reachable_def by blast
  moreover have "Option.is_none (exec_action (OpGrant monitor_pd ''p'' ''buf'' {Read, Write}) w0) = False"
    "Option.is_none (exec_action (OpMint monitor_pd ''p'' ''tool'' {Call} 7) w1) = False" by code_simp+
  ultimately show ?thesis unfolding w2_def w1_def
    using reachable_exec[OF _ exec_snd] by (metis Option.is_none_def w1_def)
qed

lemma w2_look:
  "(case m_caps w2 4 of None \<Rightarrow> False | Some c \<Rightarrow>
     c_holder c = ''p'' \<and> c_obj c = ''tool'' \<and> Call \<in> c_rights c \<and> c_badge c = Some 7)"
  "(case m_objects w2 ''tool'' of None \<Rightarrow> False | Some ob \<Rightarrow> o_kind ob = Tool \<and> o_server ob = Some ''srv'')"
  "(case m_objects w2 ''buf'' of None \<Rightarrow> False | Some ob \<Rightarrow>
     o_kind ob = Buffer \<and> o_server ob = Some ''srv'' \<and> 7 \<in> o_selected_by ob)"
  by code_simp+

lemma w2_uses:
  "\<exists>cid c b obj srv x buf. m_caps w2 cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
     (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> c_badge c = Some b \<and>
     m_objects w2 (c_obj c) = Some obj \<and> (o_kind obj = Tool \<or> o_kind obj = Sanitiser) \<and>
     o_server obj = Some srv \<and> c_holder c \<noteq> srv \<and>
     m_objects w2 x = Some buf \<and> o_kind buf = Buffer \<and> o_server buf = Some srv \<and>
     b \<in> o_selected_by buf"
proof -
  obtain c where c: "m_caps w2 4 = Some c" "c_holder c = ''p''" "c_obj c = ''tool''" "Call \<in> c_rights c" "c_badge c = Some 7"
    using w2_look(1) by (auto split: option.split_asm)
  obtain ob where ob: "m_objects w2 ''tool'' = Some ob" "o_kind ob = Tool" "o_server ob = Some ''srv''"
    using w2_look(2) by (auto split: option.split_asm)
  obtain bf where bf: "m_objects w2 ''buf'' = Some bf" "o_kind bf = Buffer" "o_server bf = Some ''srv''" "7 \<in> o_selected_by bf"
    using w2_look(3) by (auto split: option.split_asm)
  show ?thesis
    by (rule exI[of _ 4], rule exI[of _ c], rule exI[of _ 7], rule exI[of _ ob],
        rule exI[of _ "''srv''"], rule exI[of _ "''buf''"], rule exI[of _ bf])
      (use c ob bf in \<open>simp add: monitor_pd_def\<close>)
qed

lemma selected_buffers_held_nonvacuous:
  "\<exists>s cid c b obj srv x buf. reachable s \<and> m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
     (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> c_badge c = Some b \<and>
     m_objects s (c_obj c) = Some obj \<and> (o_kind obj = Tool \<or> o_kind obj = Sanitiser) \<and>
     o_server obj = Some srv \<and> c_holder c \<noteq> srv \<and>
     m_objects s x = Some buf \<and> o_kind buf = Buffer \<and> o_server buf = Some srv \<and>
     b \<in> o_selected_by buf"
  using w2_reachable w2_uses by blast

end

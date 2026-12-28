(*  Title:      Agentic_C_Requests.thy
    The six operations together: what the monitor does with any message is what the model does with
    the action that the message names.
*)

theory Agentic_C_Requests
  imports Agentic_C_Dispatch Agentic_C_Grant
begin

text \<open>The witness at the end needs this for the same reason as \<open>Agentic_C_Relation.thy\<close>.\<close>

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>The action that a request names\<close>

text \<open>The domain that a request issues a capability to, if it issues one.\<close>

primrec issues :: "request \<Rightarrow> 32 word option" where
  "issues (Grant_Req pd ob rs) = Some pd"
| "issues (Mint_Req pd ob rs b) = Some pd"
| "issues (Narrow_Req pd sl rs) = None"
| "issues (Revoke_Req pd sl) = None"
| "issues (Taint_Req pd l) = None"
| "issues (Declassify_Req pd ob b) = Some pd"

text \<open>The slot holds this capability of the model.\<close>

definition cap_in :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> cap_id \<Rightarrow> bool" where
  "cap_in cfg m s st pd sl cid \<longleftrightarrow> pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and> live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
    (\<exists>ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"

text \<open>
  A request names an action of the model if its domain, object or slot exists and its rights and badge
  are ones that the model has. The C code uses numbers where the model uses names.
\<close>

primrec names :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> request \<Rightarrow> action \<Rightarrow> bool" where
  "names cfg m s st (Grant_Req pd ob rs) a \<longleftrightarrow> pd < pd_cnt s m \<and> ob < obj_cnt s m \<and> valid_rights_word rs \<and>
    a = OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)"
| "names cfg m s st (Mint_Req pd ob rs b) a \<longleftrightarrow> pd < pd_cnt s m \<and> ob < obj_cnt s m \<and> valid_rights_word rs \<and> b \<le> 255 \<and>
    a = OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat b)"
| "names cfg m s st (Narrow_Req pd sl rs) a \<longleftrightarrow> valid_rights_word rs \<and>
    (\<exists>cid. cap_in cfg m s st pd sl cid \<and> a = OpNarrow monitor_pd cid (bits_to_rights rs))"
| "names cfg m s st (Revoke_Req pd sl) a \<longleftrightarrow> (\<exists>cid. cap_in cfg m s st pd sl cid \<and> a = OpRevoke monitor_pd cid)"
| "names cfg m s st (Taint_Req pd l) a \<longleftrightarrow> pd < pd_cnt s m \<and>
    a = OpTaint monitor_pd (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) l)"
| "names cfg m s st (Declassify_Req pd ob b) a \<longleftrightarrow> pd < pd_cnt s m \<and> ob < obj_cnt s m \<and> b \<le> 255 \<and>
    a = OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat b)"

text \<open>The model's state after an action. An action that the model refuses changes nothing.\<close>

definition after :: "action \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "after a st = (case exec_action a st of None \<Rightarrow> st | Some (_, st') \<Rightarrow> st')"

text \<open>
  The monitor's reply says what the model's result says. If the request issues a capability, the reply
  gives its slot.
\<close>

definition answers :: "c_cfg \<Rightarrow> request \<Rightarrow> (ret_val \<times> monitor_state) option \<Rightarrow> agentic_reply_C \<Rightarrow> bool" where
  "answers cfg r x rep \<longleftrightarrow> (case x of
      None \<Rightarrow> status_C rep \<in> {AGENTIC_BAD_RIGHTS, AGENTIC_DENIED, AGENTIC_BADGE_IN_USE} \<and> value_C rep = 0
    | Some (v, st') \<Rightarrow> (case v of
        RetDenied \<Rightarrow> status_C rep = AGENTIC_DENIED \<and> value_C rep = 0
      | RetCap cid \<Rightarrow> status_C rep = AGENTIC_OK \<and>
          (issues r \<noteq> None \<longrightarrow> (\<exists>c. m_caps st' cid = Some c \<and> c_slot c = unat (value_C rep)))
      | RetLabel l \<Rightarrow> status_C rep = AGENTIC_OK \<and> l = bits_to_label (c_lbl_name cfg) (value_C rep)
      | _ \<Rightarrow> status_C rep = AGENTIC_OK))"

lemma answers_simps [simp]:
  "answers cfg r None rep \<longleftrightarrow> status_C rep \<in> {AGENTIC_BAD_RIGHTS, AGENTIC_DENIED, AGENTIC_BADGE_IN_USE} \<and> value_C rep = 0"
  "answers cfg r (Some (RetDenied, t)) rep \<longleftrightarrow> status_C rep = AGENTIC_DENIED \<and> value_C rep = 0"
  "answers cfg r (Some (RetCap cid, t)) rep \<longleftrightarrow> status_C rep = AGENTIC_OK \<and>
      (issues r \<noteq> None \<longrightarrow> (\<exists>c. m_caps t cid = Some c \<and> c_slot c = unat (value_C rep)))"
  "answers cfg r (Some (RetLabel l, t)) rep \<longleftrightarrow> status_C rep = AGENTIC_OK \<and> l = bits_to_label (c_lbl_name cfg) (value_C rep)"
  "answers cfg r (Some (RetUnit, t)) rep \<longleftrightarrow> status_C rep = AGENTIC_OK"
  unfolding answers_def by simp_all

abbreviation matched where
  "matched cfg m st r a rep s' \<equiv> plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' (after a st) \<and>
    answers cfg r (exec_action a st) rep"

section \<open>Each operation\<close>

lemma after_simps: "exec_action a st = None \<Longrightarrow> after a st = st" "exec_action a st = Some (v, t) \<Longrightarrow> after a st = t"
  unfolding after_def by simp_all

lemma same_state_matched:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and none: "exec_action a st = None"
    and run: "f \<bullet> s \<lbrace> \<lambda>Res rep s'. s' = s \<and> value_C rep = 0 \<and> status_C rep = c \<rbrace>"
    and c: "c \<in> {AGENTIC_BAD_RIGHTS, AGENTIC_DENIED, AGENTIC_BADGE_IN_USE}"
  shows "f \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st r a rep s' \<rbrace>"
  by (rule runs_to_weaken[OF run]) (use rel pok none c in \<open>auto simp: after_simps split: exception_or_result_splits\<close>)

lemma grant_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st (Grant_Req pd ob rs) a" and room: "slots_C (get_c_pd s m pd) < 64"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st (Grant_Req pd ob rs) a rep s' \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m" and v: "valid_rights_word rs"
    and a: "a = OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)" using n by simp_all
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
    by (rule object_known[OF rel ob]) blast
  obtain p where p: "m_pds st (c_pd_name cfg pd) = Some p" by (rule op_state_rel_pd[OF op pd])
  let ?k = "to_kind (kind_C (get_c_obj s m ob))"
  consider (bad) "rs = 0 \<or> ?k \<notin> {Buffer, Store} \<or> Call \<in> bits_to_rights rs"
    | (out) "rs \<noteq> 0" "?k \<in> {Buffer, Store}" "Call \<notin> bits_to_rights rs" "Write \<in> bits_to_rights rs" "\<not> admits ao (p_taint p)"
    | (ok) "rs \<noteq> 0" "?k \<in> {Buffer, Store}" "Call \<notin> bits_to_rights rs" "Write \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
    by blast
  then show ?thesis
  proof cases
    case bad
    have "exec_action a st = None"
      using bad ao unfolding a by (cases ?k) (auto simp: exec_action_def exec_raw_def split: option.splits)
    then show ?thesis
      by (rule same_state_matched[OF rel pok _ agentic_grant'_refused[OF op_state_relD(1,8)[OF op]]])
        (use bad pd ob in \<open>auto\<close>)
  next
    case out
    show ?thesis
      by (rule runs_to_weaken[OF agentic_grant'_not_admitted[OF rel pok pd ob out(2) v out(3) ao(1) p out(4,5)]])
        (auto simp: a after_simps split: exception_or_result_splits)
  next
    case ok
    show ?thesis
      by (rule runs_to_weaken[OF agentic_grant'_refines[OF rel pok pd ob ok(2,1) v ok(3) room ao(1) p ok(4)]])
        (auto simp: a after_simps split: exception_or_result_splits)
  qed
qed

lemma mint_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st (Mint_Req pd ob rs b) a" and room: "slots_C (get_c_pd s m pd) < 64"
  shows "agentic_mint' m pd ob rs b \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st (Mint_Req pd ob rs b) a rep s' \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m" and v: "valid_rights_word rs" and b: "b \<le> 255"
    and a: "a = OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat b)" using n by simp_all
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
    "valid_kind_word (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  obtain p where p: "m_pds st (c_pd_name cfg pd) = Some p" by (rule op_state_rel_pd[OF op pd])
  let ?k = "kind_C (get_c_obj s m ob)" and ?u = "badge_used_C (get_c_obj s m ob).[unat b]"
  let ?buf = "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) b)"
  let ?out = "Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs"
  consider (bad) "rs = 0 \<or> ?k \<noteq> AGENTIC_KIND_TOOL \<or> b = 0 \<or> ?u \<noteq> 0"
    | (deny) "rs \<noteq> 0" "?k = AGENTIC_KIND_TOOL" "b \<noteq> 0" "?u = 0" "\<not> ?buf \<or> ?out \<and> \<not> admits ao (p_taint p)"
    | (ok) "rs \<noteq> 0" "?k = AGENTIC_KIND_TOOL" "b \<noteq> 0" "?u = 0" "?buf" "?out \<Longrightarrow> admits ao (p_taint p)"
    by blast
  then show ?thesis
  proof cases
    case bad
    have used: "unat b \<in> o_badges ao" if "b \<noteq> 0" "?u \<noteq> 0" using ao(4) badge_word[OF that(1) b] that(2) by blast
    have "?k \<noteq> AGENTIC_KIND_TOOL \<Longrightarrow> o_kind ao \<noteq> Tool" using kind_words(1) ao(2) by simp
    then have "exec_action a st = None"
      using bad ao(1) used unfolding a by (cases "b = 0") (auto simp: exec_action_def exec_raw_def badge_free_def split: option.splits)
    then show ?thesis
      by (rule same_state_matched[OF rel pok _ agentic_mint'_refused[OF op_state_relD(1,8)[OF op]]])
        (use bad pd ob in \<open>auto\<close>)
  next
    case deny
    show ?thesis
      by (rule runs_to_weaken[OF agentic_mint'_denied[OF rel pd ob deny(2,1) v deny(3) b deny(4) ao(1) p deny(5)]])
        (auto simp: a after_simps pok split: exception_or_result_splits)
  next
    case ok
    show ?thesis
      by (rule runs_to_weaken[OF agentic_mint'_refines[OF rel pok pd ob ok(2,1) v ok(3) b ok(4) room ok(5) ao(1) p ok(6)]])
        (auto simp: a after_simps split: exception_or_result_splits)
  qed
qed

lemma declassify_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st (Declassify_Req pd ob b) a" and room: "slots_C (get_c_pd s m pd) < 64"
  shows "agentic_declassify' m pd ob b \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st (Declassify_Req pd ob b) a rep s' \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m" and b: "b \<le> 255"
    and a: "a = OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat b)" using n by simp_all
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
    "valid_kind_word (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  let ?k = "kind_C (get_c_obj s m ob)" and ?u = "badge_used_C (get_c_obj s m ob).[unat b]"
  let ?buf = "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) b)"
  consider (bad) "?k \<noteq> AGENTIC_KIND_SANITISER \<or> b = 0 \<or> ?u \<noteq> 0"
    | (deny) "?k = AGENTIC_KIND_SANITISER" "b \<noteq> 0" "?u = 0" "\<not> ?buf"
    | (ok) "?k = AGENTIC_KIND_SANITISER" "b \<noteq> 0" "?u = 0" "?buf"
    by blast
  then show ?thesis
  proof cases
    case bad
    have used: "unat b \<in> o_badges ao" if "b \<noteq> 0" "?u \<noteq> 0" using ao(4) badge_word[OF that(1) b] that(2) by blast
    have "?k \<noteq> AGENTIC_KIND_SANITISER \<Longrightarrow> o_kind ao \<noteq> Sanitiser" using kind_words(2)[OF ao(3)] ao(2) by simp
    then have "exec_action a st = None"
      using bad ao(1) used unfolding a by (cases "b = 0") (auto simp: exec_action_def exec_raw_def badge_free_def split: option.splits)
    then show ?thesis
      by (rule same_state_matched[OF rel pok _ agentic_declassify'_refused[OF op_state_relD(1,8)[OF op]]])
        (use bad pd ob in \<open>auto\<close>)
  next
    case deny
    show ?thesis
      by (rule runs_to_weaken[OF agentic_declassify'_no_buffer[OF rel pd ob deny(1,2) b deny(3,4)]])
        (auto simp: a after_simps pok split: exception_or_result_splits)
  next
    case ok
    show ?thesis
      by (rule runs_to_weaken[OF agentic_declassify'_refines[OF rel pok pd ob ok(1,2) b ok(3) room ok(4)]])
        (clarsimp simp: a after_simps split: exception_or_result_splits)
  qed
qed

lemma slot_bounds:
  assumes "state_rel cfg m s st"
  shows "mon_valid s m" "pd_cnt s m \<le> 16" "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF assms]]
  show "mon_valid s m" "pd_cnt s m \<le> 16" by (rule op_state_relD(1)[OF op], rule op_state_relD(7)[OF op])
  show "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64"
    using op_state_rel_slots[OF op] by blast
qed

lemma narrow_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st (Narrow_Req pd sl rs) a"
  shows "agentic_narrow' m pd sl rs \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st (Narrow_Req pd sl rs) a rep s' \<rbrace>"
proof -
  obtain cid ac where v: "valid_rights_word rs" and a: "a = OpNarrow monitor_pd cid (bits_to_rights rs)"
    and pd: "pd < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    using n unfolding names.simps cap_in_def by blast
  show ?thesis
  proof (cases "rs AND NOT (issued_C (get_c_cap s m pd sl)) = 0")
    case True
    show ?thesis
      by (rule runs_to_weaken[OF agentic_narrow'_refines[OF rel pd sl live ac True pok]])
        (auto simp: a after_simps split: exception_or_result_splits)
  next
    case False
    show ?thesis
      by (rule same_state_matched[OF rel pok narrow_bad_rights_refused[OF ac False v, folded a],
            of _ AGENTIC_BAD_RIGHTS], rule runs_to_weaken[OF agentic_narrow'_bad_rights[OF slot_bounds[OF rel] pd sl live False]])
        (auto split: exception_or_result_splits)
  qed
qed

lemma revoke_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st (Revoke_Req pd sl) a"
  shows "agentic_revoke' m pd sl \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st (Revoke_Req pd sl) a rep s' \<rbrace>"
proof -
  obtain cid ac where a: "a = OpRevoke monitor_pd cid"
    and pd: "pd < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    using n unfolding names.simps cap_in_def by blast
  show ?thesis
    by (rule runs_to_weaken[OF agentic_revoke'_refines[OF rel pd sl live ac pok]])
      (auto simp: a after_simps split: exception_or_result_splits)
qed

section \<open>Any request\<close>

text \<open>
  If every platform call succeeds and the domain has a free slot, then the monitor reaches a state that
  matches the model's, and its reply says the same. This includes the requests that the model refuses.
\<close>

theorem request_matches:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and n: "names cfg m s st r a" and room: "\<And>pd. issues r = Some pd \<Longrightarrow> slots_C (get_c_pd s m pd) < 64"
  shows "request_call m r \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st r a rep s' \<rbrace>"
proof (cases r)
  case (Taint_Req pd l)
  have pd: "pd < pd_cnt s m" and a: "a = OpTaint monitor_pd (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) l)"
    using n unfolding Taint_Req by simp_all
  show ?thesis unfolding Taint_Req request_call.simps
    by (rule runs_to_weaken[OF agentic_taint'_refines[OF rel pd pok]])
      (auto simp: a after_simps split: exception_or_result_splits)
qed (use assms grant_matches[OF rel pok] mint_matches[OF rel pok] narrow_matches[OF rel pok] revoke_matches[OF rel pok]
    declassify_matches[OF rel pok] in simp_all)

text \<open>A request that names no action is refused, and changes nothing.\<close>

theorem request_unnamed:
  assumes rel: "state_rel cfg m s st" and n: "\<nexists>a. names cfg m s st r a"
  shows "request_call m r \<bullet> s \<lbrace> \<lambda>Res rep s'. s' = s \<and> status_C rep \<noteq> AGENTIC_OK \<and> value_C rep = 0 \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1,8)[OF op]
  note ne = AGENTIC_OK_def AGENTIC_NO_SUCH_OBJECT_def AGENTIC_NO_SUCH_SLOT_def AGENTIC_BAD_RIGHTS_def AGENTIC_DENIED_def
    AGENTIC_BADGE_IN_USE_def
  have known: "\<exists>cid. cap_in cfg m s st pd sl cid" if "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
    "live_C (get_c_cap s m pd sl) \<noteq> 0" for pd sl
    using that op_state_rel_capD[OF op that(1-3)] unfolding cap_in_def by blast
  show ?thesis
  proof (cases r)
    case (Grant_Req pd ob rs)
    show ?thesis unfolding Grant_Req request_call.simps
      by (rule runs_to_weaken[OF agentic_grant'_refused[OF mv]])
        (use n in \<open>auto simp: Grant_Req ne split: exception_or_result_splits\<close>)
  next
    case (Mint_Req pd ob rs b)
    show ?thesis unfolding Mint_Req request_call.simps
      by (rule runs_to_weaken[OF agentic_mint'_refused[OF mv]])
        (use n in \<open>auto simp: Mint_Req ne not_le split: exception_or_result_splits\<close>)
  next
    case (Declassify_Req pd ob b)
    show ?thesis unfolding Declassify_Req request_call.simps
      by (rule runs_to_weaken[OF agentic_declassify'_refused[OF mv]])
        (use n in \<open>auto simp: Declassify_Req ne not_le split: exception_or_result_splits\<close>)
  next
    case (Taint_Req pd l)
    show ?thesis unfolding Taint_Req request_call.simps
      by (rule runs_to_weaken[OF agentic_taint'_no_such_domain[OF mv(1)]])
        (use n in \<open>auto simp: Taint_Req ne split: exception_or_result_splits\<close>)
  next
    case (Revoke_Req pd sl)
    show ?thesis unfolding Revoke_Req request_call.simps
      by (rule runs_to_weaken[OF agentic_revoke'_no_such_slot[OF slot_bounds[OF rel]]])
        (use n known in \<open>auto simp: Revoke_Req ne split: exception_or_result_splits\<close>)
  next
    case (Narrow_Req pd sl rs)
    show ?thesis
    proof (cases "\<exists>cid. cap_in cfg m s st pd sl cid")
      case True
      then have sl: "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" "live_C (get_c_cap s m pd sl) \<noteq> 0"
        unfolding cap_in_def by blast+
      have "\<not> valid_rights_word rs" using n True unfolding Narrow_Req by simp
      moreover have "valid_rights_word (issued_C (get_c_cap s m pd sl))" using op_state_rel_capD[OF op sl(1-3)] by blast
      ultimately have bad: "rs AND NOT (issued_C (get_c_cap s m pd sl)) \<noteq> 0"
        unfolding valid_rights_word_def by (auto simp: word_eq_iff bit_simps)
      show ?thesis unfolding Narrow_Req request_call.simps
        by (rule runs_to_weaken[OF agentic_narrow'_bad_rights[OF slot_bounds[OF rel] sl bad]])
          (auto simp: ne split: exception_or_result_splits)
    next
      case False
      show ?thesis unfolding Narrow_Req request_call.simps
        by (rule runs_to_weaken[OF agentic_narrow'_no_such_slot[OF slot_bounds[OF rel]]])
          (use False known in \<open>auto simp: ne split: exception_or_result_splits\<close>)
    qed
  qed
qed

section \<open>Any message\<close>

theorem message_matches:
  assumes "readable s a op count" and "decode op (args_at s a (unat count)) = Some r"
    and "state_rel cfg m s st" "plat_ok (phantom_machine_state_'' s)" "names cfg m s st r act"
    and "\<And>pd. issues r = Some pd \<Longrightarrow> slots_C (get_c_pd s m pd) < 64"
  shows "agentic_dispatch' m op a count \<bullet> s \<lbrace> \<lambda>Res rep s'. matched cfg m st r act rep s' \<rbrace>"
  by (rule runs_to_same_run[OF dispatch_runs[OF assms(1)]], simp only: assms(2) option.case,
      rule request_matches[OF assms(3-6)])

theorem message_unnamed:
  assumes "readable s a op count" and "decode op (args_at s a (unat count)) = Some r"
    and "state_rel cfg m s st" "\<nexists>act. names cfg m s st r act"
  shows "agentic_dispatch' m op a count \<bullet> s \<lbrace> \<lambda>Res rep s'. s' = s \<and> status_C rep \<noteq> AGENTIC_OK \<and> value_C rep = 0 \<rbrace>"
  by (rule runs_to_same_run[OF dispatch_runs[OF assms(1)]], simp only: assms(2) option.case,
      rule request_unnamed[OF assms(3,4)])

section \<open>A message that the monitor accepts\<close>

text \<open>
  The state of \<open>Agentic_C_Witness.thy\<close>, with four words of memory below the monitor for the arguments.
\<close>

abbreviation w_args :: "64 word ptr" where "w_args \<equiv> PTR(64 word) 0x8000"

definition w_typing :: heap_typ_desc where
  "w_typing = ptr_force_type w_mon (fold (\<lambda>i. ptr_force_type (w_args +\<^sub>p int i)) [0..<4] undefined)"

definition w_message :: "64 word list \<Rightarrow> lifted_globals" where
  "w_message xs = w_c_state\<lparr>heap_typing := w_typing, heap_w64 := \<lambda>p. xs ! (unat (ptr_val p - 0x8000) div 8)\<rparr>"

lemma w_message_args: "i < 4 \<Longrightarrow> heap_w64 (w_message xs) (w_args +\<^sub>p int i) = xs ! i"
proof -
  assume "i < 4"
  then have "i \<in> {0, 1, 2, 3}" by auto
  then show ?thesis by (auto simp: w_message_def ptr_add_def)
qed

lemma memory_rights_same: "c_memory_rights_upto (s\<lparr>heap_typing := h, heap_w64 := f\<rparr>) = c_memory_rights_upto s"
proof (intro ext)
  show "c_memory_rights_upto (s\<lparr>heap_typing := h, heap_w64 := f\<rparr>) m pd ob n = c_memory_rights_upto s m pd ob n" for m pd ob n
    by (induction n) (simp_all add: Let_def)
qed

lemma w_message_rel: "state_rel w_cfg w_mon (w_message xs) w_state"
proof -
  have v: "mon_valid (w_message xs) w_mon"
    by (rule w_mon_valid[where h = "fold (\<lambda>i. ptr_force_type (w_args +\<^sub>p int i)) [0..<4] undefined"])
      (simp add: w_message_def w_typing_def)
  show ?thesis
    using w_state_rel v
    unfolding state_rel_def base_state_rel_def op_state_rel_def kernel_rel_def
    by (simp add: w_message_def heap_agentic_monitor_C_def heap_agentic_pd_C_def c_memory_rights_def memory_rights_same split del: if_split) blast
qed

text \<open>Each argument is a word of its own, below the monitor in memory.\<close>

lemma w_arg_span: "x \<in> ptr_span (w_args +\<^sub>p int i) \<Longrightarrow> i < 4 \<Longrightarrow> unat x div 8 = 0x1000 + i"
proof -
  assume "x \<in> ptr_span (w_args +\<^sub>p int i)" and i: "i < 4"
  then obtain k where k: "k < 8" and x: "x = ptr_val (w_args +\<^sub>p int i) + of_nat k" unfolding intvl_def by auto
  have "x = of_nat (0x8000 + (8 * i + k))" unfolding x by (simp add: ptr_add_def)
  then have "unat x = 0x8000 + (8 * i + k)" using i k by (simp only: unat_of_nat) simp
  then show ?thesis using k by simp
qed

lemma w_mon_span: "x \<in> ptr_span w_mon \<Longrightarrow> 0x10000 \<le> unat x"
proof -
  assume "x \<in> ptr_span w_mon"
  then obtain k where k: "k < size_of TYPE(agentic_monitor_C)" and x: "x = ptr_val w_mon + of_nat k" unfolding intvl_def by auto
  have "x = of_nat (0x10000 + k)" unfolding x by simp
  moreover have "0x10000 + k < 2 ^ 64" using k by simp
  ultimately have "unat x = 0x10000 + k" by (simp only: unat_of_nat) simp
  then show ?thesis by simp
qed

lemma w_arg_guard: "i < 4 \<Longrightarrow> c_guard (w_args +\<^sub>p int i)"
proof -
  assume i: "i < 4"
  have "0 \<notin> ptr_span (w_args +\<^sub>p int i)" using w_arg_span[OF _ i, of 0] by auto
  moreover have "i \<in> {0, 1, 2, 3}" using i by auto
  then have "ptr_aligned (w_args +\<^sub>p int i)" by (auto simp: ptr_aligned_def ptr_add_def)
  ultimately show ?thesis unfolding c_guard_def c_null_guard_def by simp
qed

lemma w_message_readable: "i < 4 \<Longrightarrow> IS_VALID(64 word) (w_message xs) (w_args +\<^sub>p int i)"
proof -
  assume i: "i < 4"
  let ?ps = "map (\<lambda>i. w_args +\<^sub>p int i) [0..<4]" and ?t = "typ_uinfo_t TYPE(64 word)"
  have apart: "distinct_prop (\<lambda>p q. disjnt (ptr_span p) (ptr_span q)) ?ps"
    unfolding distinct_prop_map
  proof (rule distinct_prop_distinct)
    fix j k assume "j \<in> set [0..<4]" "k \<in> set [0..<4]" "j \<noteq> k"
    then have "False" if "x \<in> ptr_span (w_args +\<^sub>p int j)" "x \<in> ptr_span (w_args +\<^sub>p int k)" for x
      using w_arg_span[OF that(1)] w_arg_span[OF that(2)] by simp
    then show "disjnt (ptr_span (w_args +\<^sub>p int j)) (ptr_span (w_args +\<^sub>p int k))" unfolding disjnt_iff by blast
  qed simp
  have "disjnt (ptr_span (w_args +\<^sub>p int i)) (ptr_span w_mon)"
    using w_arg_span[OF _ i] w_mon_span i by (fastforce simp: disjnt_iff)
  moreover have "valid_root_footprint (fold ptr_force_type ?ps undefined) (ptr_val (w_args +\<^sub>p int i)) ?t"
  proof (subst valid_root_footprint_fold_ptr_force_type_iff[OF _ apart])
    have "PTR(64 word) (ptr_val (w_args +\<^sub>p int i)) \<in> set ?ps" unfolding set_map using i by (intro image_eqI[of _ _ i]) (simp_all add: ptr_add_def)
    then show "valid_root_footprint undefined (ptr_val (w_args +\<^sub>p int i)) ?t \<and>
        disjnt {ptr_val (w_args +\<^sub>p int i)..+size_td ?t} (\<Union>p\<in>set ?ps. ptr_span p) \<or>
        ?t = typ_uinfo_t TYPE(64 word) \<and> PTR(64 word) (ptr_val (w_args +\<^sub>p int i)) \<in> set ?ps" by blast
  qed simp
  ultimately have "root_ptr_valid w_typing (w_args +\<^sub>p int i)"
    using w_arg_guard[OF i] unfolding root_ptr_valid_def w_typing_def
    by (simp add: valid_root_footprint_ptr_force_type_iff fold_map comp_def size_of_def)
  then show ?thesis by (intro core.root_ptr_valid_ptr_valid) (simp add: w_message_def)
qed

lemma w_message_reads: "get_c_pd (w_message xs) m pd = get_c_pd w_c_state m pd" "get_c_cap (w_message xs) m pd sl = get_c_cap w_c_state m pd sl"
  "pd_cnt (w_message xs) m = pd_cnt w_c_state m" "obj_cnt (w_message xs) m = obj_cnt w_c_state m"
  "phantom_machine_state_'' (w_message xs) = w_plat"
  by (simp_all add: w_message_def heap_agentic_monitor_C_def heap_agentic_pd_C_def w_plat_in fun_eq_iff)

lemma w_message_list: "args_at (w_message [x, y]) w_args 2 = [x, y]" "args_at (w_message [x, y, z]) w_args 3 = [x, y, z]"
  unfolding args_at_def by (simp_all add: upt_conv_Cons w_message_args[of 0, simplified] w_message_args[of 1, simplified] w_message_args[of 2, simplified])

lemma w_grant_more: "exec_action (OpGrant monitor_pd ''d'' ''o'' {Read}) w_state \<noteq> None"
  by (simp add: exec_action_def w_exec w_look w_buffer_def w_object_def w_pd_def monitor_pd_def a_store_def split: prod.splits)

text \<open>
  The assumptions of @{thm [source] message_matches} can be met. The first message revokes a capability,
  and the model's state changes. The second grants one to a domain with a free slot.
\<close>

theorem message_witness:
  "\<exists>cfg m s st a r act. reachable st \<and> state_rel cfg m s st \<and> plat_ok (phantom_machine_state_'' s) \<and>
    readable s a 4 2 \<and> decode 4 (args_at s a 2) = Some r \<and> names cfg m s st r act \<and>
    map_option c_rights (m_caps st 6) = Some {Write} \<and> m_caps (after act st) 6 = None"
  "\<exists>cfg m s st a r act pd. reachable st \<and> state_rel cfg m s st \<and> plat_ok (phantom_machine_state_'' s) \<and>
    readable s a 1 3 \<and> decode 1 (args_at s a 3) = Some r \<and> names cfg m s st r act \<and>
    issues r = Some pd \<and> slots_C (get_c_pd s m pd) < 64 \<and> exec_action act st \<noteq> None"
proof -
  have ok: "plat_ok (phantom_machine_state_'' (w_message xs))" for xs by (simp add: w_message_reads w_plat_def)
  have re: "readable (w_message xs) w_args op count" for xs op count
    unfolding readable_def arity_def using w_message_readable by auto
  have c: "m_caps w_state 6 = Some wc3" "c_holder wc3 \<noteq> monitor_pd" "c_rights wc3 = {Write}"
    using w_look(8) by (simp_all add: w_cap_def monitor_pd_def)
  let ?st' = "leave_servers w_state (cleanup_one wc3 {Write} (w_state\<lparr>m_caps := (m_caps w_state)(6 := None)\<rparr>))"
  have "after (OpRevoke monitor_pd 6) w_state = ?st'"
    unfolding after_def using exec_revoke[OF base_state_rel_cut_inv[OF state_rel_base[OF w_state_rel]] c(1,2)] c(3) by simp
  then have gone: "m_caps (after (OpRevoke monitor_pd 6) w_state) 6 = None"
    using w_lose_out[of None wc3] by (simp add: w_cap_def names_eq_def)
  have "cap_in w_cfg w_mon (w_message [0, 3]) w_state 0 3 6"
    unfolding cap_in_def w_message_reads w_counts w_pd_fields using c(1) w_live(3) w_cap_matches(3) unfolding w_caps by simp
  then have n: "names w_cfg w_mon (w_message [0, 3]) w_state (Revoke_Req 0 3) (OpRevoke monitor_pd 6)" by auto
  have d: "decode 4 (args_at (w_message [0, 3]) w_args 2) = Some (Revoke_Req 0 3)"
    unfolding w_message_list by (simp add: decode_def op_words is_32bit_def)
  have "map_option c_rights (m_caps w_state 6) = Some {Write}" using c by simp
  then show "\<exists>cfg m s st a r act. reachable st \<and> state_rel cfg m s st \<and> plat_ok (phantom_machine_state_'' s) \<and>
    readable s a 4 2 \<and> decode 4 (args_at s a 2) = Some r \<and> names cfg m s st r act \<and>
    map_option c_rights (m_caps st 6) = Some {Write} \<and> m_caps (after act st) 6 = None"
    using w_reachable w_message_rel ok re d n gone by blast
  have n: "names w_cfg w_mon (w_message [0, 0, 1]) w_state (Grant_Req 0 0 1) (OpGrant monitor_pd ''d'' ''o'' {Read})"
    by (simp add: w_message_reads w_counts w_names valid_rights_word_def bits_to_rights_def)
  have d: "decode 1 (args_at (w_message [0, 0, 1]) w_args 3) = Some (Grant_Req 0 0 1)"
    unfolding w_message_list by (simp add: decode_def op_words is_32bit_def)
  have "issues (Grant_Req 0 0 1) = Some 0" "slots_C (get_c_pd (w_message [0, 0, 1]) w_mon 0) < 64"
    unfolding w_message_reads w_pd_fields by simp_all
  then show "\<exists>cfg m s st a r act pd. reachable st \<and> state_rel cfg m s st \<and> plat_ok (phantom_machine_state_'' s) \<and>
    readable s a 1 3 \<and> decode 1 (args_at s a 3) = Some r \<and> names cfg m s st r act \<and>
    issues r = Some pd \<and> slots_C (get_c_pd s m pd) < 64 \<and> exec_action act st \<noteq> None"
    using w_reachable w_message_rel ok re d n w_grant_more by blast
qed

end

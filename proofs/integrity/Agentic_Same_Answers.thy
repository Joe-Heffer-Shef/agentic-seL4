(*
 * The kernel's answer to a request, worked out from what the thread itself has: its registers, its capabilities and its message buffer.
 * Two runs in which a domain has the same of these get the same answer, whatever else differs.
 *)

theory Agentic_Same_Answers
  imports Agentic_Programs_Alike
begin

section \<open>Two states in which a look-up has one and the same result\<close>

definition same_result :: "'s \<Rightarrow> 's \<Rightarrow> ('s, 'r) nondet_monad \<Rightarrow> bool" where
  "same_result s1 s2 f \<longleftrightarrow> (\<exists>r. fst (f s1) \<subseteq> {(r, s1)} \<and> fst (f s2) \<subseteq> {(r, s2)})"

lemma same_result_eq:
  assumes "same_result s1 s2 f" "(r1, x1) \<in> fst (f s1)" "(r2, x2) \<in> fst (f s2)" shows "r1 = r2"
  using assms unfolding same_result_def by fastforce

lemma same_return: "same_result s1 s2 (return r)" "same_result s1 s2 (returnOk r)" "same_result s1 s2 (throwError e)"
  unfolding same_result_def returnOk_def throwError_def by (auto simp: return_def)

lemma same_fail: "same_result s1 s2 fail" unfolding same_result_def by (auto simp: fail_def)

lemma same_bind:
  assumes f: "same_result s1 s2 f" and g: "\<And>r. same_result s1 s2 (g r)" shows "same_result s1 s2 (f >>= g)"
proof -
  obtain r where r: "fst (f s1) \<subseteq> {(r, s1)}" "fst (f s2) \<subseteq> {(r, s2)}" using f unfolding same_result_def by blast
  obtain q where q: "fst (g r s1) \<subseteq> {(q, s1)}" "fst (g r s2) \<subseteq> {(q, s2)}" using g[of r] unfolding same_result_def by blast
  have "fst ((f >>= g) s1) \<subseteq> {(q, s1)}" "fst ((f >>= g) s2) \<subseteq> {(q, s2)}"
    using r q by (fastforce simp: in_bind_split)+
  then show ?thesis unfolding same_result_def by blast
qed

lemma same_bindE:
  assumes f: "same_result s1 s2 f" and g: "\<And>r. same_result s1 s2 (g r)" shows "same_result s1 s2 (f >>=E g)"
  unfolding bindE_def by (rule same_bind[OF f]) (simp add: lift_def same_return g split: sum.split)

lemma after_bindE:
  assumes "(y, s') \<in> fst ((f >>=E g) s)"
  shows "(\<exists>e. (Inl e, s') \<in> fst (f s) \<and> y = Inl e) \<or> (\<exists>r s''. (Inr r, s'') \<in> fst (f s) \<and> (y, s') \<in> fst (g r s''))"
proof -
  obtain v s'' where v: "(v, s'') \<in> fst (f s)" "(y, s') \<in> fst (lift g v s'')" using assms unfolding bindE_def in_bind_split by (metis prod.collapse)
  then show ?thesis by (cases v) (auto simp: lift_def throwError_def return_def)
qed

lemma one_bindE:
  "fst (f s) \<subseteq> {(Inr q, s)} \<Longrightarrow> fst (g q s) \<subseteq> {(x, s)} \<Longrightarrow> fst ((f >>=E g) s) \<subseteq> {(x, s)}"
  "fst (f s) \<subseteq> {(Inl e, s)} \<Longrightarrow> fst ((f >>=E g) s) \<subseteq> {(Inl e, s)}"
  by (auto dest!: after_bindE dest: subsetD)

lemma same_bindE':
  assumes f: "same_result s1 s2 f" and g: "\<And>r. (Inr r, s1) \<in> fst (f s1) \<or> (Inr r, s2) \<in> fst (f s2) \<Longrightarrow> same_result s1 s2 (g r)"
  shows "same_result s1 s2 (f >>=E g)"
proof -
  obtain r where r: "fst (f s1) \<subseteq> {(r, s1)}" "fst (f s2) \<subseteq> {(r, s2)}" using f unfolding same_result_def by blast
  show ?thesis
  proof (cases "\<exists>q. r = Inr q \<and> ((r, s1) \<in> fst (f s1) \<or> (r, s2) \<in> fst (f s2))")
    case True
    then obtain q where q: "r = Inr q" "same_result s1 s2 (g q)" using g by blast
    then obtain x where x: "fst (g q s1) \<subseteq> {(x, s1)}" "fst (g q s2) \<subseteq> {(x, s2)}" unfolding same_result_def by blast
    have "fst ((f >>=E g) s1) \<subseteq> {(x, s1)}" "fst ((f >>=E g) s2) \<subseteq> {(x, s2)}"
      by (rule one_bindE(1)[where f=f and g=g, OF r(1)[unfolded q(1)] x(1)], rule one_bindE(1)[where f=f and g=g, OF r(2)[unfolded q(1)] x(2)])
    then show ?thesis unfolding same_result_def by blast
  next
    case no: False
    show ?thesis
    proof (cases r)
      case (Inl e)
      have "fst ((f >>=E g) s1) \<subseteq> {(Inl e, s1)}" "fst ((f >>=E g) s2) \<subseteq> {(Inl e, s2)}"
        by (rule one_bindE(2)[where f=f and g=g, OF r(1)[unfolded Inl]], rule one_bindE(2)[where f=f and g=g, OF r(2)[unfolded Inl]])
      then show ?thesis unfolding same_result_def by blast
    next
      case (Inr q)
      then have "fst (f s1) = {}" "fst (f s2) = {}" using r no by auto
      then have "fst ((f >>=E g) s1) = {}" "fst ((f >>=E g) s2) = {}" by (auto dest: after_bindE)
      then show ?thesis unfolding same_result_def by simp
    qed
  qed
qed

lemma same_liftM: "same_result s1 s2 f \<Longrightarrow> same_result s1 s2 (liftM h f)"
  unfolding liftM_def by (rule same_bind) (simp_all add: same_return)

lemma same_liftE: "same_result s1 s2 f \<Longrightarrow> same_result s1 s2 (liftE f)"
  unfolding liftE_def by (rule same_bind) (simp_all add: same_return)

lemma same_handle: "same_result s1 s2 f \<Longrightarrow> (\<And>e. same_result s1 s2 (h e)) \<Longrightarrow> same_result s1 s2 (f <handle2> h)"
  unfolding handleE'_def by (rule same_bind) (simp_all add: same_return split: sum.split)

lemma same_when: "same_result s1 s2 f \<Longrightarrow> same_result s1 s2 (whenE P f)"
  unfolding whenE_def by (simp add: same_return)

lemma same_gets: "f s1 = f s2 \<Longrightarrow> same_result s1 s2 (gets f)"
  unfolding same_result_def by (auto simp: simpler_gets_def)

lemma same_mapM: "(\<And>x. x \<in> set xs \<Longrightarrow> same_result s1 s2 (f x)) \<Longrightarrow> same_result s1 s2 (mapM f xs)"
  by (induction xs) (simp_all add: mapM_simps same_return same_bind)

lemma same_mapME: "(\<And>x. same_result s1 s2 (f x)) \<Longrightarrow> same_result s1 s2 (mapME f xs)"
  by (induction xs) (simp_all add: mapME_Nil mapME_Cons same_return same_bindE)

section \<open>The two states of one thread\<close>

text \<open>
  \<open>holds_same t s1 s2\<close>: the thread \<open>t\<close> has the same capabilities to ask with in both states, and the same message buffer. \<open>asks_same t s1 s2\<close>: it has its
  turn in both and asks the kernel for the same. So it also has the same registers, but for the place where its program goes on.
\<close>

definition buffer_place :: "det_state \<Rightarrow> obj_ref \<Rightarrow> obj_ref option" where
  "buffer_place s t = (case (map_option tcb_ipc_buffer (get_tcb t s), caps_of_state s (t, tcb_cnode_index 4)) of
     (Some b, Some (ArchObjectCap (AARCH64_A.FrameCap p R sz False m))) \<Rightarrow> Some (p + (b && mask (AARCH64.pageBitsForSize sz)))
   | _ \<Rightarrow> None)"

definition holds_same :: "obj_ref \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "holds_same t s1 s2 \<longleftrightarrow> caps_of_state s1 (t, tcb_cnode_index 0) = caps_of_state s2 (t, tcb_cnode_index 0)
     \<and> (\<forall>q n g i. caps_of_state s1 (t, tcb_cnode_index 0) = Some (CNodeCap q n g) \<longrightarrow> caps_of_state s1 (q, i) = caps_of_state s2 (q, i))
     \<and> caps_of_state s1 (t, tcb_cnode_index 4) = caps_of_state s2 (t, tcb_cnode_index 4)
     \<and> map_option tcb_ipc_buffer (get_tcb t s1) = map_option tcb_ipc_buffer (get_tcb t s2)
     \<and> (\<forall>b i. buffer_place s1 t = Some b \<and> i < 1024 \<longrightarrow> underlying_memory (machine_state s1) (b + of_nat i) = underlying_memory (machine_state s2) (b + of_nat i))"

definition asks_same :: "obj_ref \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "asks_same t s1 s2 \<longleftrightarrow> cur_thread s1 = t \<and> cur_thread s2 = t
     \<and> (\<exists>r1 r2. registers_in t s1 = Some r1 \<and> registers_in t s2 = Some r2 \<and> same_but_place r1 r2) \<and> holds_same t s1 s2"

lemma cap_got:
  fixes s :: det_state
  shows "(c, s') \<in> fst (get_cap p s) \<longleftrightarrow> s' = s \<and> caps_of_state s p = Some c"
proof
  assume "(c, s') \<in> fst (get_cap p s)"
  then have "get_cap p s = ({(c, s)}, False)" "s' = s" using get_cap_det2 by blast+
  then show "s' = s \<and> caps_of_state s p = Some c" using get_cap_caps_of_state[of p s c] by simp
next
  assume "s' = s \<and> caps_of_state s p = Some c"
  then show "(c, s') \<in> fst (get_cap p s)" using get_cap_caps_of_state[of p s c] by simp
qed

lemma same_get_cap:
  fixes s1 s2 :: det_state
  assumes "caps_of_state s1 p = caps_of_state s2 p" shows "same_result s1 s2 (get_cap p)"
  unfolding same_result_def using assms by (intro exI[of _ "the (caps_of_state s1 p)"]) (auto simp: cap_got)

lemma same_tcb_field:
  fixes s1 s2 :: det_state
  assumes "map_option f (get_tcb t s1) = map_option f (get_tcb t s2)" "\<And>x. same_result s1 s2 (g x)"
  shows "same_result s1 s2 (gets_the (get_tcb t) >>= (\<lambda>tcb. g (f tcb)))"
proof (cases "get_tcb t s1")
  case None
  then have "get_tcb t s2 = None" using assms(1) by simp
  then show ?thesis using None by (auto simp: same_result_def in_monad gets_the_def)
next
  case (Some a)
  then obtain b where b: "get_tcb t s2 = Some b" "f b = f a" using assms(1) by (cases "get_tcb t s2") auto
  have "(gets_the (get_tcb t) >>= (\<lambda>tcb. g (f tcb))) s1 = g (f a) s1" "(gets_the (get_tcb t) >>= (\<lambda>tcb. g (f tcb))) s2 = g (f a) s2"
    using Some b by (simp_all add: bind_def gets_the_def simpler_gets_def assert_opt_def return_def)
  then show ?thesis using assms(2)[of "f a"] unfolding same_result_def by simp
qed

lemma same_word:
  fixes s1 s2 :: det_state
  assumes "\<And>j. j < 8 \<Longrightarrow> underlying_memory (machine_state s1) (p + of_nat j) = underlying_memory (machine_state s2) (p + of_nat j)"
  shows "same_result s1 s2 (do_machine_op (AARCH64.loadWord p))"
proof -
  let ?w = "\<lambda>s :: det_state. word_rcat (map (\<lambda>i. underlying_memory (machine_state s) (p + (7 - of_int i))) [0 .. 7]) :: machine_word"
  have one: "fst (do_machine_op (AARCH64.loadWord p) s) \<subseteq> {(?w s, s)}" for s :: det_state
    by (auto simp: do_machine_op_def AARCH64.loadWord_def in_monad select_f_def simpler_gets_def bind_def assert_def return_def fail_def simpler_modify_def split: if_splits)
  have idx: "(7 - of_int i :: machine_word) = of_nat (nat (7 - i))" if "i \<in> set [0 .. 7]" for i using that by (simp add: of_nat_nat)
  have "?w s1 = ?w s2"
    by (rule arg_cong[where f=word_rcat], rule map_cong[OF refl]) (simp only: idx, rule assms, auto)
  then show ?thesis unfolding same_result_def using one[of s1] one[of s2] by metis
qed

lemma few_extra: "unat (mi_extra_caps (data_to_message_info w)) \<le> 3"
proof -
  have "mi_extra_caps (data_to_message_info w) \<le> 3"
    by (simp add: data_to_message_info_def mask_def) (rule word_and_le1)
  then show ?thesis by (simp add: word_le_nat_alt)
qed

context
  fixes s1 s2 :: det_state and t :: obj_ref
  assumes same: "asks_same t s1 s2" and flat: "\<And>c. can_use s1 t c \<Longrightarrow> \<not> is_cnode_cap c"
begin

lemma same_slot_lookup: "same_result s1 s2 (lookup_slot_for_thread t ref)"
proof -
  have table: "map_option tcb_ctable (get_tcb t s1) = map_option tcb_ctable (get_tcb t s2)"
  proof -
    have a: "map_option tcb_ctable (get_tcb t s) = (if get_tcb t s = None then None else caps_of_state s (t, tcb_cnode_index 0))" for s :: det_state
      by (cases "get_tcb t s") (auto simp: caps_of_state_tcb_index_trans tcb_cnode_map_def)
    have n: "get_tcb t s1 \<noteq> None" "get_tcb t s2 \<noteq> None" using same unfolding asks_same_def holds_same_def registers_in_def by (auto split: option.splits)
    have "caps_of_state s1 (t, tcb_cnode_index 0) = caps_of_state s2 (t, tcb_cnode_index 0)" using same unfolding asks_same_def holds_same_def by blast
    then show ?thesis unfolding a[of s1] a[of s2] if_not_P[OF n(1)] if_not_P[OF n(2)] by blast
  qed
  obtain tcb where tcb: "get_tcb t s1 = Some tcb" using same unfolding asks_same_def holds_same_def registers_in_def by auto
  have root: "caps_of_state s1 (t, tcb_cnode_index 0) = Some (tcb_ctable tcb)"
    using tcb by (simp add: caps_of_state_tcb_index_trans tcb_cnode_map_def)
  have res: "same_result s1 s2 (resolve_address_bits (tcb_ctable tcb, ref))"
  proof (cases "is_cnode_cap (tcb_ctable tcb)")
    case False
    then show ?thesis unfolding resolve_address_bits_def by (subst resolve_address_bits'.simps) (cases "tcb_ctable tcb"; simp add: same_return)
  next
    case True
    then obtain q b g where q: "tcb_ctable tcb = CNodeCap q b g" by (auto simp: is_cap_simps)
    have slot: "caps_of_state s1 (q, i) = caps_of_state s2 (q, i)" for i using same root[unfolded q] unfolding asks_same_def holds_same_def by blast
    have next': "same_result s1 s2 (liftE (get_cap (q, i)) >>=E (\<lambda>c. if is_cnode_cap c then resolve_address_bits' TYPE(det_ext) (c, rest) else returnOk ((q, i), rest)))" for i rest
    proof (rule same_bindE', rule same_liftE, rule same_get_cap, rule slot)
      fix c assume "(Inr c, s1) \<in> fst (liftE (get_cap (q, i)) s1) \<or> (Inr c, s2) \<in> fst (liftE (get_cap (q, i)) s2)"
      then have "caps_of_state s1 (q, i) = Some c" using slot[of i] by (auto simp: in_monad cap_got)
      then have "can_use s1 t c" using root[unfolded q] unfolding can_use_def by blast
      then show "same_result s1 s2 (if is_cnode_cap c then resolve_address_bits' TYPE(det_ext) (c, rest) else returnOk ((q, i), rest))"
        using flat by (simp add: same_return)
    qed
    show ?thesis
      unfolding resolve_address_bits_def q
      apply (subst resolve_address_bits'.simps)
      apply (simp only: cap.case)
      apply (split if_split, intro conjI impI, rule same_fail)
      apply (simp only: K_bind_def fun_app_def)
      apply (intro same_bindE same_when same_return)
      apply (split if_split, intro conjI impI, rule same_return)
      apply (rule next')
      done
  qed
  have tables: "\<exists>u. get_tcb t s2 = Some u \<and> tcb_ctable u = tcb_ctable tcb" using table tcb by (cases "get_tcb t s2") auto
  then obtain u where u: "get_tcb t s2 = Some u" "tcb_ctable u = tcb_ctable tcb" by blast
  have "lookup_slot_for_thread t ref s1 = resolve_address_bits (tcb_ctable tcb, ref) s1" "lookup_slot_for_thread t ref s2 = resolve_address_bits (tcb_ctable tcb, ref) s2"
    unfolding lookup_slot_for_thread_def using tcb u
    by (simp_all add: bindE_def liftE_def bind_def gets_the_def simpler_gets_def assert_opt_def return_def lift_def)
  then show ?thesis using res unfolding same_result_def by simp
qed

lemma flat_too: "can_use s2 t c \<Longrightarrow> \<not> is_cnode_cap c"
proof -
  assume "can_use s2 t c"
  then have "can_use s1 t c" using same unfolding can_use_def asks_same_def holds_same_def by metis
  then show ?thesis by (rule flat)
qed

end

lemma slot_place:
  assumes flat: "\<And>c. can_use st t c \<Longrightarrow> \<not> is_cnode_cap c"
    and found: "(Inr r, x) \<in> fst (lookup_slot_for_thread t ref st)"
  shows "\<exists>q n g. caps_of_state st (t, tcb_cnode_index 0) = Some (CNodeCap q n g) \<and> fst (fst r) = q"
proof -
  have res: "\<lbrace>\<lambda>s. s = st\<rbrace> resolve_address_bits (root, cref) \<lbrace>\<lambda>r s. s = st \<and> (\<exists>q n g. root = CNodeCap q n g \<and> fst (fst r) = q)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
    if own: "\<And>q b g i c. root = CNodeCap q b g \<Longrightarrow> caps_of_state st (q, i) = Some c \<Longrightarrow> can_use st t c" for root cref
  proof (cases "is_cnode_cap root")
    case False
    then show ?thesis unfolding resolve_address_bits_def by (subst resolve_address_bits'.simps) (cases root; wpsimp)
  next
    case True
    then obtain q b g where root: "root = CNodeCap q b g" by (auto simp: is_cap_simps)
    note own = own[OF root]
    show ?thesis
      unfolding resolve_address_bits_def root
      apply (subst resolve_address_bits'.simps)
      apply (simp only: cap.case)
      apply (rule hoare_pre)
       apply (wp get_cap_wp | simp add: Let_def split del: if_split)+
          apply (rule hoare_FalseE)
         apply wpsimp
        apply (wpsimp wp: get_cap_wp)+
      apply (fastforce simp: cte_wp_at_caps_of_state dest: own flat)
      done
  qed
  have "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_thread t ref \<lbrace>\<lambda>r _. \<exists>q n g. caps_of_state st (t, tcb_cnode_index 0) = Some (CNodeCap q n g) \<and> fst (fst r) = q\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding lookup_slot_for_thread_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>tcb s. s = st \<and> get_tcb t st = Some tcb"])
     apply wpsimp
    apply (rule known(2))
    apply (rule hoare_strengthen_postE, rule res)
      apply (fastforce simp: can_use_def caps_of_state_tcb_index_trans tcb_cnode_map_def)
     apply (auto simp: caps_of_state_tcb_index_trans tcb_cnode_map_def)
    done
  from yields[OF this found] show ?thesis by simp
qed

context
  fixes s1 s2 :: det_state and t :: obj_ref
  assumes same: "asks_same t s1 s2" and flat: "\<And>c. can_use s1 t c \<Longrightarrow> \<not> is_cnode_cap c"
begin

lemma same_cap_and_slot: "same_result s1 s2 (lookup_cap_and_slot t ref)"
  unfolding lookup_cap_and_slot_def fun_app_def
proof (rule same_bindE', rule same_slot_lookup[OF same flat], assumption)
  fix r assume "(Inr r, s1) \<in> fst (lookup_slot_for_thread t ref s1) \<or> (Inr r, s2) \<in> fst (lookup_slot_for_thread t ref s2)"
  then have "\<exists>q n g. caps_of_state s1 (t, tcb_cnode_index 0) = Some (CNodeCap q n g) \<and> fst (fst r) = q"
    using slot_place[of s1 t, OF flat] slot_place[of s2 t, OF flat_too[OF same flat]] same unfolding asks_same_def holds_same_def by metis
  then have "caps_of_state s1 (fst r) = caps_of_state s2 (fst r)" using same unfolding asks_same_def holds_same_def by (cases "fst r") auto
  then show "same_result s1 s2 (case r of (slot, cr) \<Rightarrow> liftE (get_cap slot) >>=E (\<lambda>c. returnOk (c, slot)))"
    by (cases r) (simp add: same_bindE same_liftE same_get_cap same_return)
qed

lemma same_buffer: "same_result s1 s2 (AARCH64_A.lookup_ipc_buffer False t)"
proof -
  have c: "caps_of_state s1 (t, tcb_cnode_index 4) = caps_of_state s2 (t, tcb_cnode_index 4)"
    and b: "map_option tcb_ipc_buffer (get_tcb t s1) = map_option tcb_ipc_buffer (get_tcb t s2)" using same unfolding asks_same_def holds_same_def by blast+
  have r: "same_result s1 s2 (thread_get tcb_ipc_buffer t)" unfolding thread_get_def fun_app_def by (rule same_tcb_field[OF b]) (rule same_return)
  show ?thesis
    unfolding AARCH64_A.lookup_ipc_buffer_def
    apply (rule same_bind[OF r])
    apply (simp only: return_bind)
    apply (rule same_bind[OF same_get_cap[OF c]])
    apply (simp add: same_return split: cap.split AARCH64_A.arch_cap.split bool.split if_split)
    done
qed

lemma same_extra_words:
  assumes "buf = None \<or> buf = buffer_place s1 t" "unat (mi_extra_caps info) \<le> 3"
  shows "same_result s1 s2 (get_extra_cptrs buf info)"
proof (cases buf)
  case None
  then show ?thesis by (simp add: same_return)
next
  case (Some b)
  then have b: "buffer_place s1 t = Some b" using assms(1) by simp
  have "same_result s1 s2 (load_word_offs b i)" if "i \<in> set [buffer_cptr_index ..< buffer_cptr_index + unat (mi_extra_caps info)]" for i
    unfolding load_word_offs_def fun_app_def
  proof (rule same_word)
    fix j :: nat assume j: "j < 8"
    have "i * word_size + j < 1024" using that assms(2) j by (simp add: buffer_cptr_index_def msg_max_length_def word_size_def)
    then have "underlying_memory (machine_state s1) (b + of_nat (i * word_size + j)) = underlying_memory (machine_state s2) (b + of_nat (i * word_size + j))"
      using same b unfolding asks_same_def holds_same_def by blast
    then show "underlying_memory (machine_state s1) (b + of_nat (i * word_size) + of_nat j) = underlying_memory (machine_state s2) (b + of_nat (i * word_size) + of_nat j)"
      by (simp add: add.assoc)
  qed
  then show ?thesis unfolding Some by (simp only: get_extra_cptrs.simps fun_app_def) (rule same_liftM, rule same_mapM)
qed

lemma buffer_value:
  fixes s :: det_state
  assumes "(b, x) \<in> fst (AARCH64_A.lookup_ipc_buffer False u s)" shows "b = None \<or> b = buffer_place s u"
proof -
  have "\<lbrace>\<lambda>s'. s' = s\<rbrace> AARCH64_A.lookup_ipc_buffer False u \<lbrace>\<lambda>b _. b = None \<or> b = buffer_place s u\<rbrace>"
    unfolding AARCH64_A.lookup_ipc_buffer_def
    by (wpsimp wp: get_cap_wp thread_get_wp') (auto simp: buffer_place_def cte_wp_at_caps_of_state get_tcb_ko_at[symmetric] AARCH64_A.arch_cap.case)
  from use_valid[OF assms this] show ?thesis by simp
qed

lemma same_place_of_buffer: "buffer_place s2 t = buffer_place s1 t"
  using same unfolding asks_same_def holds_same_def buffer_place_def by simp

lemma same_look_up:
  assumes "unat (mi_extra_caps info) \<le> 3" shows "same_result s1 s2 (look_up t info ptr)"
  unfolding look_up_def cap_fault_on_failure_def fun_app_def
proof (rule same_bindE)
  show "same_result s1 s2 (lookup_cap_and_slot t ptr <handle2> throwError \<circ> CapFault (of_bl ptr) False)"
    by (rule same_handle[OF same_cap_and_slot]) (simp add: same_return)
next
  fix found :: "cap \<times> cslot_ptr"
  obtain cap slot where f: "found = (cap, slot)" by (cases found)
  show "same_result s1 s2 (case found of (cap, slot) \<Rightarrow> liftE (AARCH64_A.lookup_ipc_buffer False t) >>=E
      (\<lambda>buf. lookup_extra_caps t buf info >>=E (\<lambda>extra. returnOk (slot, cap, extra, buf))))"
    unfolding f prod.case
  proof (rule same_bindE', rule same_liftE, rule same_buffer)
  fix buf
  assume "(Inr buf, s1) \<in> fst (liftE (AARCH64_A.lookup_ipc_buffer False t) s1) \<or> (Inr buf, s2) \<in> fst (liftE (AARCH64_A.lookup_ipc_buffer False t) s2)"
  then have b: "buf = None \<or> buf = buffer_place s1 t" using buffer_value same_place_of_buffer by (auto simp: in_monad)
  show "same_result s1 s2 (lookup_extra_caps t buf info >>=E (\<lambda>extra. returnOk (slot, cap, extra, buf)))"
    unfolding lookup_extra_caps_def cap_fault_on_failure_def fun_app_def
    by (intro same_bindE same_liftE same_extra_words[OF b assms] same_mapME same_handle same_cap_and_slot; simp add: same_return)
  qed
qed

end

lemma register_read:
  assumes r: "registers_in t s = Some r" and x: "(v, x) \<in> fst (as_user t (getRegister k) s)"
  shows "v = r k \<and> x = s"
proof -
  have "x = s" using use_valid[OF x user_getreg_inv[where P="\<lambda>x. x = s"]] by simp
  moreover have "v = r k"
    using r x by (clarsimp simp: as_user_def registers_in_def in_monad AARCH64.getRegister_def gets_the_def select_f_def
        gets_def get_def AARCH64_A.arch_tcb_context_get_def AARCH64_A.arch_tcb_get_registers_def split: option.splits)
  ultimately show ?thesis by blast
qed

lemma message_from:
  assumes "registers_in (cur_thread s) s = Some r" "message info ptr s"
  shows "info = data_to_message_info (r AARCH64_A.msg_info_register)" "ptr = data_to_cptr (r AARCH64_A.cap_register)"
  using assms(2) unfolding message_def get_message_info_def
  by (auto simp: in_monad dest!: register_read[OF assms(1)])

section \<open>The exact answer\<close>

text \<open>What the kernel puts in the registers of a thread that asks with the capability \<open>c\<close>.\<close>

definition answer_to :: "bool \<Rightarrow> cap \<Rightarrow> registers \<Rightarrow> registers" where
  "answer_to calling c r = (if \<not> calling then r else if \<not> can_send c then refused r else case c of NotificationCap _ _ _ \<Rightarrow> accepted r | _ \<Rightarrow> r)"

definition exact_answer :: "det_state \<Rightarrow> bool \<Rightarrow> registers \<Rightarrow> registers \<Rightarrow> bool" where
  "exact_answer s calling r r' \<longleftrightarrow> (\<exists>info ptr x. message info ptr s \<and> (x, s) \<in> fst (look_up (cur_thread s) info ptr s)
     \<and> r' = (case x of Inl _ \<Rightarrow> r | Inr found \<Rightarrow> answer_to calling (fst (snd found)) r))"

context Arch begin

lemma pc_apart: "NextIP \<noteq> badge_register" "NextIP \<noteq> msg_info_register" "NextIP \<notin> set msg_registers" "NextIP \<noteq> cap_register"
  "FaultIP \<noteq> badge_register" "FaultIP \<noteq> msg_info_register" "FaultIP \<notin> set msg_registers"
  by (simp_all add: cap_register_def capRegister_def msg_info_register_def msgInfoRegister_def msg_registers_def badge_register_def badgeRegister_def
      msgRegisters_def upto_enum_def fromEnum_def toEnum_def enum_register)

end

lemma answer_place: "same_but_place r r' \<Longrightarrow> same_but_place (answer_to calling c r) (answer_to calling c r')"
proof -
  assume s: "same_but_place r r'"
  note p = Arch.pc_apart
  show ?thesis
  proof (cases "\<not> calling \<or> can_send c \<and> \<not> (\<exists>n b R. c = NotificationCap n b R)")
    case True
    then have "answer_to calling c x = x" for x by (cases c) (auto simp: answer_to_def)
    then show ?thesis using s by simp
  next
    case False
    then have "(\<forall>x. answer_to calling c x = accepted x) \<or> (\<forall>x. answer_to calling c x = refused x)" by (cases c) (auto simp: answer_to_def)
    moreover have "restarted (answer_regs l msg x) = answer_regs l msg (restarted x)" for l msg x
      using p set_take_subset[of "length msg" AARCH64_A.msg_registers] by (auto simp: restarted_def answer_regs_def fun_eq_iff)
    ultimately show ?thesis using s unfolding same_but_place_def accepted_def refused_def by auto
  qed
qed

theorem exact_answers_same:
  assumes same: "asks_same t s1 s2" and flat: "\<And>c. can_use s1 t c \<Longrightarrow> \<not> is_cnode_cap c"
    and one: "registers_in t s1 = Some r1" "exact_answer s1 calling r1 r1'" and two: "registers_in t s2 = Some r2" "exact_answer s2 calling r2 r2'"
  shows "same_but_place r1' r2'"
proof -
  have cur: "cur_thread s1 = t" "cur_thread s2 = t" and r: "same_but_place r1 r2" using same one(1) two(1) unfolding asks_same_def holds_same_def by auto
  obtain info ptr x where x: "message info ptr s1" "(x, s1) \<in> fst (look_up t info ptr s1)" "r1' = (case x of Inl _ \<Rightarrow> r1 | Inr found \<Rightarrow> answer_to calling (fst (snd found)) r1)"
    using one(2) unfolding exact_answer_def cur by blast
  obtain info' ptr' y where y: "message info' ptr' s2" "(y, s2) \<in> fst (look_up t info' ptr' s2)" "r2' = (case y of Inl _ \<Rightarrow> r2 | Inr found \<Rightarrow> answer_to calling (fst (snd found)) r2)"
    using two(2) unfolding exact_answer_def cur by blast
  note m = message_from[OF one(1)[folded cur(1)] x(1)] message_from[OF two(1)[folded cur(2)] y(1)]
  have k: "r1 k = r2 k" if "k \<noteq> AARCH64.NextIP" for k
    using fun_cong[OF r[unfolded same_but_place_def restarted_def], of k] that by simp
  have "AARCH64_A.msg_info_register \<noteq> AARCH64.NextIP" "AARCH64_A.cap_register \<noteq> AARCH64.NextIP" using Arch.pc_apart by metis+
  then have i: "info' = info" "ptr' = ptr" unfolding m using k by simp_all
  have "x = y" by (rule same_result_eq[OF same_look_up[OF same flat] x(2) y(2)[unfolded i]]) (simp_all add: m few_extra)
  then show ?thesis unfolding x(3) y(3) using r answer_place[OF r] by (cases y) simp_all
qed


text \<open>What a thread asks the kernel to do with the capability that it names.\<close>

fun asked_with :: "cap \<Rightarrow> invocation \<Rightarrow> bool" where
  "asked_with (EndpointCap ep b R) i \<longleftrightarrow> AllowWrite \<in> R \<and> i = InvokeEndpoint ep b False (AllowGrantReply \<in> R)"
| "asked_with (NotificationCap n b R) i \<longleftrightarrow> AllowWrite \<in> R \<and> i = InvokeNotification n b"
| "asked_with _ _ \<longleftrightarrow> False"

lemma both_ends:
  "\<lbrace>P\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace> \<Longrightarrow> \<lbrace>P'\<rbrace> f \<lbrace>Q'\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace> \<Longrightarrow> \<lbrace>\<lambda>s. P s \<and> P' s\<rbrace> f \<lbrace>\<lambda>r s. Q r s \<and> Q' r s\<rbrace>, \<lbrace>E\<rbrace>"
  unfolding validE_def valid_def
  apply clarsimp
  apply (drule spec, drule(1) mp)+
  apply (drule(1) bspec)+
  apply (auto split: sum.splits)
  done

lemma signal_leaves_state:
  "\<lbrace>\<lambda>s. invs s \<and> states s t = Some Structures_A.Restart\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Restart\<rbrace>"
proof (rule pointwise, elim conjE)
  fix s0 assume s0: "invs s0" "states s0 t = Some Structures_A.Restart"
  show "\<lbrace>\<lambda>s. s = s0\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Restart\<rbrace>"
    apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule send_signal_effect[where m="mail s0"])
     apply (simp add: s0)
    using s0(2) by (auto simp: signalled_def mail_def)
qed

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
    and r: "registers_in (cur_thread st) st = Some r"
begin

lemma decode_exact:
  assumes found: "message info ptr st" "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found
     \<lbrace>\<lambda>i _. \<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i\<rbrace>,
     \<lbrace>\<lambda>e _. e = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)\<rbrace>" (is "\<lbrace>_\<rbrace> _ \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>e _. ?E e\<rbrace>")
proof -
  obtain slot cap extra buf where f: "found = (slot, cap, extra, buf)" by (cases found)
  have own: "addressed st cap" unfolding addressed_def by (rule exI[of _ info], rule exI[of _ ptr], rule exI[of _ found]) (simp add: found, simp add: f)
  have kind: "plain_cap aag C cap" using plain addressed_own[OF st plain r own] unfolding plain_own by blast
  have a: "exact_answer st calling r (answer_to calling cap r)" unfolding exact_answer_def
    by (rule exI[of _ info], rule exI[of _ ptr], rule exI[of _ "Inr found"]) (simp add: found, simp add: f)
  have no: "exact_answer st calling r (if calling then refused r else r)" if "\<not> can_send cap" using a that by (simp add: answer_to_def split: if_splits)
  have dec: "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl cap ex \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>e _. ?E e\<rbrace>" for l args p sl ex
  proof (cases cap)
    case (EndpointCap ep b R)
    have go: "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl (EndpointCap ep b R) ex \<lbrace>\<lambda>i _. Q i\<rbrace>, \<lbrace>\<lambda>e _. E e\<rbrace>"
      if "AllowSend \<in> R \<Longrightarrow> Q (InvokeEndpoint ep b False (AllowGrantReply \<in> R))" "AllowSend \<notin> R \<Longrightarrow> E (InvalidCapability 0)" for Q E
      using that kind unfolding EndpointCap by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wpsimp)
    show ?thesis unfolding EndpointCap
      by (rule go, rule exI[of _ cap]) (use a no EndpointCap in simp_all)
  next
    case (NotificationCap n b R)
    have go: "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl (NotificationCap n b R) ex \<lbrace>\<lambda>i _. Q i\<rbrace>, \<lbrace>\<lambda>e _. E e\<rbrace>"
      if "AllowSend \<in> R \<Longrightarrow> Q (InvokeNotification n b)" "AllowSend \<notin> R \<Longrightarrow> E (InvalidCapability 0)" for Q E
      using that by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wpsimp)
    show ?thesis unfolding NotificationCap
      by (rule go, rule exI[of _ cap]) (use a no NotificationCap in simp_all)
  next
    case NullCap
    have go: "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl NullCap ex \<lbrace>\<lambda>i _. Q i\<rbrace>, \<lbrace>\<lambda>e _. E e\<rbrace>" if "E (InvalidCapability 0)" for Q E
      using that by (simp add: decode_invocation_def; wpsimp)
    show ?thesis unfolding NullCap by (rule go) (use no NullCap in simp_all)
  qed (use kind in simp_all)
  show ?thesis
    unfolding decode_def f prod.case fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<top>\<top>"], wpsimp)
    apply (rule dec)
    done
qed

lemma perform_exact:
  assumes i: "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)"
    and call: "calling \<Longrightarrow> blocking"
  shows "\<lbrace>\<lambda>s. invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s \<and> cur_thread s = (cur_thread st) \<and> states s (cur_thread st) = Some Structures_A.Restart\<rbrace>
     perform_invocation blocking calling i
     \<lbrace>\<lambda>reply s. reply = [] \<and> regs (cur_thread st) r s \<and> (calling \<and> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<longrightarrow> states s (cur_thread st) \<noteq> Some Structures_A.Restart)
       \<and> ((\<exists>n b. i = InvokeNotification n b) \<longrightarrow> states s (cur_thread st) = Some Structures_A.Restart)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  have sig: "\<lbrace>\<lambda>s. invs s \<and> states s (cur_thread st) = Some Structures_A.Restart\<rbrace> perform_invocation blocking calling i
     \<lbrace>\<lambda>_ s. (\<exists>n b. i = InvokeNotification n b) \<longrightarrow> states s (cur_thread st) = Some Structures_A.Restart\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
  proof (cases "\<exists>n b. i = InvokeNotification n b")
    case False
    then show ?thesis by (simp add: hoareE_TrueI)
  next
    case True
    then obtain n b where i: "i = InvokeNotification n b" by blast
    show ?thesis unfolding i
      apply simp
      apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. states s (cur_thread st) = Some Structures_A.Restart"])
       apply (simp only: liftE_validE)
       apply (rule signal_leaves_state)
      apply wpsimp
      done
  qed
  show ?thesis
    by (rule hoare_strengthen_postE[OF hoare_weaken_preE[OF both_ends[OF perform_own[OF st plain r i call] sig]]]) auto
qed

end

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
    and r: "registers_in (cur_thread st) st = Some r"
begin

theorem invocation_exact:
  assumes call: "calling \<Longrightarrow> blocking"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> exact_answer st calling r r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  note own = me_facts[OF st plain r]
  let ?P = "\<lambda>s. \<exists>r'. regs (cur_thread st) r' s \<and> exact_answer st calling r r'"
  have carry_out: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st \<and> (\<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i)\<rbrace>
      doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for i
  proof (rule known(2)[OF _, simplified conj_assoc])
    assume "valid_invocation i st \<and> (\<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i)"
    then obtain c where v: "valid_invocation i st" and c: "exact_answer st calling r (answer_to calling c r)" "asked_with c i" by blast
    have i': "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)" using c(2) by (cases c) auto
    have now: "st_tcb_at active (cur_thread st) st" "invs st" using st(1,2) by (simp_all add: ct_in_state_def)
    have idle: "(cur_thread st) \<noteq> idle_thread st" using now by (auto dest: st_tcb_at_idle_thread)
    have cap: "ex_nonz_cap_to (cur_thread st) st" by (rule st_tcb_ex_cap[OF now(1) invs_iflive[OF now(2)]]) auto
    have refs: "st_tcb_at (\<lambda>x. tcb_st_refs_of x = tcb_st_refs_of Restart \<and> \<not> awaiting_reply x) (cur_thread st) st"
      by (rule pred_tcb_weakenE[OF now(1)]) (case_tac "itcb_state tcb"; simp)
    have awake': "st_tcb_at (\<lambda>x. \<not> halted x) (cur_thread st) st" by (rule pred_tcb_weakenE[OF now(1)]) (case_tac "itcb_state tcb"; simp)
    have a: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s \<and> cur_thread s = (cur_thread st) \<and> states s (cur_thread st) = Some Structures_A.Restart\<rbrace>"
    proof -
      have a5: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. states s (cur_thread st) = Some Structures_A.Restart\<rbrace>"
        by (rule hoare_strengthen_post, rule hoare_weaken_pre, rule state_mail[where P="\<lambda>m. fst m (cur_thread st) = Some Structures_A.Restart"]) (simp_all add: mail_def)
      have a1: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. invs\<rbrace>"
        by (rule hoare_weaken_pre, rule sts_invs_minor2) (simp add: refs[simplified] awake' now(2) cap idle)
      have a2: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. awake (cur_thread st)\<rbrace>"
        unfolding awake_def by (rule hoare_weaken_pre, rule state_mail) (simp add: mail_def)
      have a3: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. regs (cur_thread st) r\<rbrace>"
        by (rule hoare_weaken_pre, rule set_thread_state_registers) (simp add: r)
      have a4: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. cur_thread s = (cur_thread st)\<rbrace>"
        by (rule hoare_weaken_pre, rule set_thread_state_ct) simp
      show ?thesis by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF a1 hoare_vcg_conj_lift[OF a3 hoare_vcg_conj_lift[OF a2 hoare_vcg_conj_lift[OF a4 a5]]]]]) simp
    qed
    have quiet: "exact_answer st calling r r" if "\<not> (\<exists>n b. i = InvokeNotification n b)"
      using c that by (cases c) (auto simp: answer_to_def split: if_splits)
    note p = perform_exact[OF st plain r i' call]
    have restart: "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> \<not> (calling \<and> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr))\<rbrace>
        do when calling (reply_from_kernel (cur_thread st) (0, [])); set_thread_state (cur_thread st) Running od \<lbrace>\<lambda>_. ?P\<rbrace>"
    proof (cases calling)
      case True
      have "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> \<not> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr)\<rbrace>
          reply_from_kernel (cur_thread st) (0, []) \<lbrace>\<lambda>_ s. regs (cur_thread st) (accepted r) s \<and> \<not> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr)\<rbrace>"
        by (rule hoare_vcg_conj_lift, rule yes_exact) wp
      then show ?thesis
        apply (simp add: True)
        apply (rule bind_wp_fwd, assumption)
        apply (rule hoare_weaken_pre, rule set_thread_state_registers)
        using c True i' by (cases c) (auto simp: answer_to_def)
    next
      case False
      show ?thesis
        apply (simp add: False)
        apply (rule hoare_weaken_pre, rule set_thread_state_registers)
        using c(1) False by (auto simp: answer_to_def)
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace>
      doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule a)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p, assumption)
      apply (subst fun_app_def, rule without_preemption_wp)
      apply (rename_tac reply, case_tac "reply \<noteq> []", simp, simp only: not_not simp_thms fun_app_def)
      apply (rule bind_wp[OF _ gts_sp])
      apply (rename_tac state, case_tac "state = Structures_A.Restart")
       apply (simp only: thread_state.case K_bind_def)
       apply (rule hoare_weaken_pre, rule restart[unfolded K_bind_def])
       apply (clarsimp simp: states_st)
      apply (cases "\<exists>n b. i = InvokeNotification n b")
       apply (rule hoare_weaken_pre[where P'="\<lambda>_. False"], simp add: valid_def)
       apply (clarsimp simp: states_st)
      apply (rule hoare_weaken_pre[where P'="regs (cur_thread st) r"])
       apply (rule hoare_strengthen_post[where Q'="\<lambda>_. regs (cur_thread st) r"])
        apply (case_tac state; simp; wpsimp)
       using quiet apply blast
      apply simp
      done
  qed
  have body: "\<lbrace>\<lambda>s. s = st\<rbrace> syscall (look_up (cur_thread st) info ptr)
      (\<lambda>fault. when blocking $ handle_fault (cur_thread st) fault)
      (decode (cur_thread st) info ptr)
      (\<lambda>err. when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err)
      (\<lambda>i. doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE) \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>f s. s = st \<and> (Inl f, st) \<in> fst (look_up (cur_thread st) info ptr st)" and P_err="\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> (\<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i)"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st \<and> err = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)\<rbrace>
        when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?P\<rbrace>" for err
    proof (rule known(1))
      assume e: "err = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)"
      then have m: "msg_from_syscall_error err = (2, [0])" by simp
      show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?P\<rbrace>"
      proof (cases calling)
        case True
        show ?thesis
          apply (simp only: True when_def if_True fun_app_def m)
          apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule no_exact[of _ r])
          using r e True by auto
      next
        case False
        then show ?thesis using r e by wpsimp
      qed
    qed
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st\<rbrace>
        decode (cur_thread st) info ptr found
        \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> (\<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i)\<rbrace>,
        \<lbrace>\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)\<rbrace>" for found
    proof (rule known(2))
      assume f: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st"
      have a: "\<lbrace>\<lambda>s. s = st \<and> decodable found st\<rbrace> decode (cur_thread st) info ptr found
          \<lbrace>\<lambda>i s. s = st \<and> (Inr i, st) \<in> fst (decode (cur_thread st) info ptr found st) \<and> valid_invocation i st\<rbrace>,
          \<lbrace>\<lambda>e s. s = st \<and> (Inl e, st) \<in> fst (decode (cur_thread st) info ptr found st)\<rbrace>"
        by (rule remember_both[OF decode_inv decode_valid])
      show "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found
        \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> (\<exists>c. exact_answer st calling r (answer_to calling c r) \<and> asked_with c i)\<rbrace>,
        \<lbrace>\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> exact_answer st calling r (if calling then refused r else r)\<rbrace>"
        using a decode_exact[OF st plain r m conjunct1[OF f], of calling] f
        unfolding validE_def valid_def by (fastforce split: sum.splits)
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up (cur_thread st) info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st\<rbrace>, \<lbrace>\<lambda>f s. s = st \<and> (Inl f, st) \<in> fst (look_up (cur_thread st) info ptr st)\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m st(1) in auto)
    show "\<lbrace>\<lambda>s. s = st \<and> (Inl f, st) \<in> fst (look_up (cur_thread st) info ptr st)\<rbrace> when blocking $ handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>" for f
    proof (rule known(1))
      assume f: "(Inl f, st) \<in> fst (look_up (cur_thread st) info ptr st)"
      have "exact_answer st calling r r" unfolding exact_answer_def using m f by (intro exI conjI) auto
      then have same: "?P s" if "regs (cur_thread st) r s" for s using that by blast
      show "\<lbrace>\<lambda>s. s = st\<rbrace> when blocking $ handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>"
      proof (cases blocking)
      case True
      have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>"
        by (rule hoare_strengthen_post, rule fault_keeps[OF own(4,2,3) r], assumption, erule same)
      then show ?thesis by (simp add: True when_def)
    next
      case False
      have "?P st" by (rule same[OF r])
      then show ?thesis by (simp add: False when_def valid_def return_def)
      qed
    qed
  qed (rule carry_out)
  show ?thesis
    unfolding handle_invocation_alt
    apply (rule bindE_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = (cur_thread st)"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> (cur_thread st)", simp, simp only: not_not simp_thms)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>info s. s = st \<and> (info, st) \<in> fst (get_message_info (cur_thread st) st)"])
     apply (subst fun_app_def, rule without_preemption_wp, rule hoare_weaken_pre, rule remember, rule get_mi_inv, simp)
    apply (rename_tac info)
    apply (rule_tac Q'="\<lambda>ptr s. s = st \<and> message info ptr st" in bindE_wp_fwd)
     apply (subst fun_app_def, rule without_preemption_wp)
     apply (rule hoare_strengthen_post, rule hoare_vcg_conj_lift[OF remember hoare_vcg_prop], wpsimp)
     apply (simp add: message_def)
    apply (rename_tac ptr, case_tac "\<not> message info ptr st", simp)
    apply (simp only: not_not simp_thms, rule body, assumption)
    done
qed

end


section \<open>One whole kernel entry\<close>

fun sends :: "event \<Rightarrow> bool" where
  "sends (SyscallEvent SysSend) = True"
| "sends (SyscallEvent SysNBSend) = True"
| "sends (SyscallEvent SysCall) = True"
| "sends _ = False"

text \<open>
  \<open>own_answer s ev r r'\<close>: the registers \<open>r'\<close> that the kernel leaves a thread that entered it with \<open>ev\<close> and does not wait for a message. Only a request
  can change them.
\<close>

definition own_answer :: "det_state \<Rightarrow> event \<Rightarrow> registers \<Rightarrow> registers \<Rightarrow> bool" where
  "own_answer s ev r r' \<longleftrightarrow> (if sends ev then exact_answer s (ev = SyscallEvent SysCall) r r' else r' = r)"

theorem request_exact:
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st" and answer: "may_answer st"
    and plain: "plain_thread aag C (cur_thread st) (view st)" and r: "registers_in (cur_thread st) st = Some r"
    and ev: "ev \<noteq> event.Interrupt" "\<not> waits_for ev" and step: "(x, s) \<in> fst (call_kernel ev st)"
  shows "\<exists>r1 r'. own_answer st ev r r1 \<and> told_nothing r1 r' \<and> regs (cur_thread st) r' s"
proof (cases "sends ev")
  case False
  then have "\<not> (ev = SyscallEvent SysCall)" by auto
  then have "r1 = r" if "entry_answer st ev r r1" for r1 using that ev(2) unfolding entry_answer_def kernel_answer_def by blast
  then show ?thesis using request_tells[OF st answer plain r ev(1) step] False unfolding own_answer_def by auto
next
  case True
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> own_answer st ev r r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if "calling \<longleftrightarrow> ev = SyscallEvent SysCall" "calling \<Longrightarrow> blocking" for calling blocking
    by (rule hoare_strengthen_postE[OF invocation_exact[OF st plain r that(2)]]) (use that(1) True in \<open>auto simp: own_answer_def\<close>)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> own_answer st ev r r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    using True
  proof (cases rule: sends.elims(2))
    case 1 then show ?thesis using asks[of False True] by (simp add: handle_send_def)
  next
    case 2 then show ?thesis using asks[of False False] by (simp add: handle_send_def)
  next
    case 3 then show ?thesis using asks[of True True] by (simp add: handle_call_def)
  qed
  from entry_ends[OF this step] show ?thesis .
qed

lemma own_answers_same:
  assumes same: "asks_same t s1 s2" and flat: "\<And>c. can_use s1 t c \<Longrightarrow> \<not> is_cnode_cap c"
    and one: "registers_in t s1 = Some r1" "own_answer s1 ev r1 r1'" and two: "registers_in t s2 = Some r2" "own_answer s2 ev r2 r2'"
  shows "same_but_place r1' r2'"
proof (cases "sends ev")
  case True
  then show ?thesis using exact_answers_same[OF same flat one(1) _ two(1)] one(2) two(2) unfolding own_answer_def by simp
next
  case False
  then show ?thesis using same one two unfolding own_answer_def asks_same_def holds_same_def by auto
qed

section \<open>The same request of a domain in two runs\<close>

lemma saved_holds:
  assumes "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" "(r', s1') \<in> fst (save_registers tc' (cur_thread s') s')" "holds_same t s s'"
  shows "holds_same t s1 s1'"
proof -
  have one: "caps_of_state s1 = caps_of_state s \<and> map_option tcb_ipc_buffer (get_tcb t s1) = map_option tcb_ipc_buffer (get_tcb t s)
      \<and> machine_state s1 = machine_state s" if "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for r s1 tc s
    using same_view_caps[OF saved_view[OF that]] registers_saved[OF that] by (auto simp: get_tcb_def)
  note a = one[OF assms(1)] and b = one[OF assms(2)]
  have "buffer_place s1 t = buffer_place s t" unfolding buffer_place_def using a by simp
  then show ?thesis using assms(3) a b unfolding holds_same_def by simp
qed

context sel4_memory
begin

text \<open>
  \<open>own_kept d s s'\<close>: what a step of \<open>d\<close> leaves as it was in the memory that only \<open>d\<close> reads. It speaks only of message buffers and of devices, because
  the kernel changes no other memory (\<open>domain_entry_calm\<close>).
\<close>

definition own_kept :: "'d \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_kept d s s' \<longleftrightarrow> (\<forall>pa \<in> reads_from (thread d) s. \<not> on_shared d pa \<longrightarrow>
     device_state (machine_state s') (ptrFromPAddr pa) = device_state (machine_state s) (ptrFromPAddr pa)
     \<and> ((\<exists>t. ptrFromPAddr pa \<in> auth_ipc_buffers s t)
        \<longrightarrow> underlying_memory (machine_state s') (ptrFromPAddr pa) = underlying_memory (machine_state s) (ptrFromPAddr pa)))"

text \<open>\<open>enters_with ev d g\<close>: the domain \<open>d\<close> has just entered the kernel, for a request, a yield or a fault. It does not wait for a message.\<close>

definition enters_with :: "event \<Rightarrow> 'd \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "enters_with ev d g \<longleftrightarrow> snd (snd g) = Some ev \<and> ev \<noteq> event.Interrupt \<and> \<not> waits_for ev \<and> cur_thread (snd (fst g)) = thread d"

lemma entry_exact:
  assumes step: "(g, g1) \<in> domain_steps {d}" and here: "pages_in_place g access" and enter: "enters_with ev d g"
  obtains q s1 r r1 r' where "(q, s1) \<in> fst (save_registers (fst (fst g)) (cur_thread (snd (fst g))) (snd (fst g)))"
    "cur_thread s1 = thread d" "program_regs g (thread d) = Some r" "registers_in (thread d) s1 = Some r" "own_answer s1 ev r r1" "told_nothing r1 r'"
    "program_regs g1 (thread d) = Some r'" "\<And>c. can_use s1 (thread d) c \<Longrightarrow> \<not> is_cnode_cap c"
proof -
  let ?t = "thread d"
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  obtain tc' s' m' e' where g': "g1 = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have run: "may_run aag U s" using go by simp
  have ev: "e = Some ev" "ev \<noteq> event.Interrupt" "\<not> waits_for ev" "cur_thread s = ?t" using enter unfolding enters_with_def g by simp_all
  obtain uop u where st: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()" and u: "u \<in> U"
    using step unfolding domain_steps_def untrusted_step_def g g' by auto
  have "space_held s d" using placed unfolding placed_def by blast
  then obtain x where x: "x \<in> domain_cnodes use cn bits s" "pasObjectAbs aag ?t = pasObjectAbs aag x"
    unfolding space_held_def by auto
  have running: "ct_running s" and mode: "m = KernelMode" using go ev(1,2) by (cases m; auto)+
  have "(tc', s') \<in> fst (kernel_entry ev tc s)"
    using st unfolding ev(1) mode by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_registers[OF this] obtain p s1 q where e: "(q, s1) \<in> fst (save_registers tc (cur_thread s) s)" "(p, s') \<in> fst (call_kernel ev s1)"
    "registers_in (cur_thread s') s' = Some (user_regs_of tc')" by blast
  note s1 = saved_may_run[OF run u e(1)] and keep = saved_in[OF e(1)]
  have regs: "program_regs g ?t = Some (user_regs_of tc)" using running ev(4) unfolding program_regs_def g by simp
  have now: "registers_in ?t s1 = Some (user_regs_of tc)" using keep(1)[of ?t] ev(4) by simp
  have after: "program_regs g1 ?t = registers_in ?t s'" using e(3) unfolding program_regs_def g' by auto
  have caps: "caps_of_state s1 = caps_of_state s" using same_view_caps[OF saved_view[OF e(1)]] by simp
  have x1: "x \<in> domain_cnodes use cn bits s1" "pasObjectAbs aag (cur_thread s1) = pasObjectAbs aag x"
    using x caps s1 ev(4) by (simp_all add: domain_cnodes_def)
  have run1: "may_run aag U s1" "ct_running s1" and c1: "cur_thread s1 = ?t" using s1 running ev(4) by simp_all
  note p = plain_domain[OF x1 run1 saved_on_plan[OF plan run u e(1)]]
  have "einvs s1" "schact_is_rct s1" using run1(1) by (simp_all add: may_run_def)
  from request_exact[OF this(1) active_from_running[OF run1(2)] this(2) p(2,1) _ ev(2,3) e(2), unfolded c1, OF now]
  obtain r1 r' where a: "own_answer s1 ev (user_regs_of tc) r1" "told_nothing r1 r'" "registers_in ?t s' = Some r'" by blast
  show ?thesis
    by (rule that[OF _ c1 regs now a(1,2)]) (use e(1) a(3) after plain_flat[OF p(1)[unfolded c1]] in \<open>simp_all add: g\<close>)
qed

lemma entry_keeps:
  assumes step: "(g, g1) \<in> domain_steps {d}" and here: "pages_in_place g access" and enter: "enters_with ev d g"
    and home: "own_mappings aag (pasObjectAbs aag mt) (snd (fst g))" and kept: "own_kept d (snd (fst g)) (snd (fst g1))"
  shows "own_alike d (snd (fst g)) (snd (fst g1))"
proof -
  let ?t = "thread d" and ?me = "pasObjectAbs aag mt"
  have un: "(g, g1) \<in> untrusted_step aag U" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))" using step unfolding domain_steps_def by auto
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  obtain tc' s' m' e' where g': "g1 = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have here': "pages_in_place g1 access" by (rule still_step_placed[OF _ here]) (use un in blast)
  have placed': "placed s' access" and inv': "invs s'" using here' unfolding pages_in_place_def g' by (simp_all add: may_run_def)
  have inv: "invs s" using go by (simp add: may_run_def)
  have held: "space_held s d" using placed unfolding placed_def by blast
  then obtain x where x: "x \<in> domain_cnodes use cn bits s" "pasObjectAbs aag ?t = pasObjectAbs aag x"
    unfolding space_held_def by auto
  have ev: "e = Some ev" "cur_thread s = ?t" using enter unfolding enters_with_def g by simp_all
  have mode: "m = KernelMode" using go ev(1) by (cases m) auto
  have calm: "calm aag ?me p v s'" if "calm aag ?me p v s" for p v
    using domain_entry_calm[OF un[unfolded g mode ev(1)] go[unfolded mode ev(1)] plan _ _ that, of x] vcpu x ev(2) by (simp add: g g')
  have maps: "AARCH64.ptable_lift ?t s' = AARCH64.ptable_lift ?t s" "AARCH64.ptable_rights ?t s' = AARCH64.ptable_rights ?t s"
    using same_spaces_maps[OF still_step_spaces[OF _ here, of g1, unfolded g g' fst_conv snd_conv] held inv inv'] un unfolding g g' by blast+
  have reads: "reads_from ?t s' = reads_from ?t s" unfolding reads_from_def maps ..
  have "own_alike d s s'"
    unfolding own_alike_def maps
  proof (intro conjI ballI refl)
    fix pa assume pa: "pa \<in> reads_from ?t s"
    let ?p = "ptrFromPAddr pa"
    note f = readable_frame[OF pa inv] readable_frame[OF pa[folded reads] inv']
    have "device_state (machine_state s) ?p = device_state (machine_state s') ?p \<and> (\<not> on_shared d pa \<longrightarrow> underlying_memory (machine_state s) ?p = underlying_memory (machine_state s') ?p)"
    proof (cases "on_shared d pa")
      case False
      have "underlying_memory (machine_state s') ?p = underlying_memory (machine_state s) ?p" if "\<forall>t. ?p \<notin> auth_ipc_buffers s t"
        using calm[of ?p "underlying_memory (machine_state s) ?p"] that home unfolding calm_parts g by simp
      then show ?thesis using False kept pa unfolding own_kept_def g g' fst_conv snd_conv by metis
    next
      case True
      then obtain x where x: "(x, d) \<in> shared" "pa && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)" unfolding on_shared_def by blast
      let ?i = "ucast pa :: 12 word"
      have "pa = AARCH64.addrFromPPtr (page x) + (pa && mask pageBits)" using x(2) by (metis word_plus_and_or_coroll2 add.commute)
      moreover have "pa && mask pageBits = ucast ?i" by (rule word_eqI) (auto simp: word_size nth_ucast pageBits_def word_ao_nth)
      ultimately have "pa = AARCH64.addrFromPPtr (page x) + ucast ?i" by simp
      then have p: "?p = page x + ucast ?i" unfolding AARCH64.addrFromPPtr_def ptrFromPAddr_def by (rule across)
      have "device_state (machine_state s) ?p = None" "device_state (machine_state s') ?p = None"
        unfolding p using frame_no_device[OF shared_frame[OF placed inv x(1)] inv] frame_no_device[OF shared_frame[OF placed' inv' x(1)] inv'] by blast+
      then show ?thesis using True by simp
    qed
    then show "device_state (machine_state s) ?p = device_state (machine_state s') ?p" "AARCH64_A.in_user_frame ?p s = AARCH64_A.in_user_frame ?p s'"
      "\<not> on_shared d pa \<longrightarrow> user_mem s ?p = user_mem s' ?p"
      using f unfolding AARCH64.user_mem_def by auto
  qed
  then show ?thesis unfolding g g' by simp
qed

text \<open>The kernel writes to no shared page when a domain enters it.\<close>

lemma entry_pages:
  assumes step: "(g, g1) \<in> domain_steps {d}" and here: "pages_in_place g access" and enter: "enters_with ev d g"
    and hid: "hidden (snd (fst g))" and x: "x \<in> objects"
  shows "page_bytes (snd (fst g1)) x = page_bytes (snd (fst g)) x"
proof -
  let ?me = "pasObjectAbs aag mt"
  have un: "(g, g1) \<in> untrusted_step aag U" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))" using step unfolding domain_steps_def by auto
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have "space_held s d" using placed unfolding placed_def by blast
  then obtain q where q: "q \<in> domain_cnodes use cn bits s" "pasObjectAbs aag (thread d) = pasObjectAbs aag q"
    unfolding space_held_def by auto
  have ev: "e = Some ev" "cur_thread s = thread d" using enter unfolding enters_with_def g by simp_all
  have mode: "m = KernelMode" using go ev(1) by (cases m) auto
  have "calm aag ?me (page x + ucast i) (page_bytes s x i) s" for i
    using hid x unfolding hidden_def calm_parts g by (simp add: page_bytes_def)
  then have "calm aag ?me (page x + ucast i) (page_bytes s x i) (snd (fst g1))" for i
    using domain_entry_calm[OF un[unfolded g mode ev(1)] go[unfolded mode ev(1)] plan _ _, of q] vcpu q ev(2) by (simp add: g)
  then show ?thesis unfolding g by (simp add: calm_parts page_bytes_def fun_eq_iff)
qed

text \<open>
  A domain that has the same to itself in both runs enters the kernel in both with the same event. Then it has the same to itself again. It has the
  same registers because the kernel's answer depends only on what the domain has.
\<close>

theorem same_request_alike:
  assumes one: "(g, g1) \<in> domain_steps {d}" "pages_in_place g access" "enters_with ev d g"
      "own_mappings aag (pasObjectAbs aag mt) (snd (fst g))" "own_kept d (snd (fst g)) (snd (fst g1))"
    and two: "(g', g1') \<in> domain_steps {d}" "pages_in_place g' access'" "enters_with ev d g'"
      "own_mappings aag (pasObjectAbs aag mt) (snd (fst g'))" "own_kept d (snd (fst g')) (snd (fst g1'))"
    and same: "alike d g g'" "holds_same (thread d) (snd (fst g)) (snd (fst g'))"
  shows "alike d g1 g1'"
proof -
  let ?t = "thread d"
  obtain q s1 r r1 r2 where a: "(q, s1) \<in> fst (save_registers (fst (fst g)) (cur_thread (snd (fst g))) (snd (fst g)))" "cur_thread s1 = ?t"
    "program_regs g ?t = Some r" "registers_in ?t s1 = Some r" "own_answer s1 ev r r1" "told_nothing r1 r2" "program_regs g1 ?t = Some r2"
    "\<And>c. can_use s1 ?t c \<Longrightarrow> \<not> is_cnode_cap c" by (rule entry_exact[OF one(1-3)]) blast
  obtain q' s1' r' r1' r2' where b: "(q', s1') \<in> fst (save_registers (fst (fst g')) (cur_thread (snd (fst g'))) (snd (fst g')))" "cur_thread s1' = ?t"
    "program_regs g' ?t = Some r'" "registers_in ?t s1' = Some r'" "own_answer s1' ev r' r1'" "told_nothing r1' r2'" "program_regs g1' ?t = Some r2'"
    by (rule entry_exact[OF two(1-3)]) blast
  have place: "same_but_place r r'" using same(1) a(3) b(3) unfolding alike_def by simp
  have asks: "asks_same ?t s1 s1'" unfolding asks_same_def using a(2,4) b(2,4) place saved_holds[OF a(1) b(1) same(2)] by simp
  have "same_but_place r1 r1'" by (rule own_answers_same[OF asks a(8) a(4,5) b(4,5)])
  then have regs: "same_but_place r2 r2'"
    using same_but_place_eq(3)[OF same_but_place_eq(2)[OF told_nothing_place[OF a(6)]] same_but_place_eq(3)[OF _ told_nothing_place[OF b(6)]]] by blast
  have "own_alike d (snd (fst g1)) (snd (fst g1'))"
    by (rule own_alike_trans[OF own_alike_sym[OF entry_keeps[OF one]] own_alike_trans[OF _ entry_keeps[OF two]]]) (use same(1) in \<open>simp add: alike_def\<close>)
  then show ?thesis unfolding alike_def using a(7) b(7) regs by simp
qed

end

end

(*
 * agentic_set_up sets up the monitor from a table. It makes the calls that Agentic_C_Setup allows,
 * so the monitor starts in a state that satisfies state_rel.
 *)

theory Agentic_C_Start
  imports Agentic_C_Failure
begin

section \<open>Calls that are accepted\<close>

primrec accepts :: "agentic_monitor_C ptr \<Rightarrow> setup_request \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "accepts m Add_PD s = (pd_cnt s m < 16)"
| "accepts m (Add_Object kind label clearance server) s = (obj_cnt s m < 32 \<and> known_server m s server)"
| "accepts m (Set_Badges ob lo hi) s = badges_ok m s ob lo hi"

primrec all_accepted :: "agentic_monitor_C ptr \<Rightarrow> setup_request list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "all_accepted m [] s = True"
| "all_accepted m (r # rs) s = (accepts m r s \<and> all_accepted m rs (c_setup_call m r s))"

lemma all_accepted_append [simp]:
  "all_accepted m (xs @ ys) s \<longleftrightarrow> all_accepted m xs s \<and> all_accepted m ys (fold (c_setup_call m) xs s)"
  by (induction xs arbitrary: s) auto

definition tables_ok :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "tables_ok m s \<equiv> mon_valid s m \<and> pd_cnt s m \<le> 16 \<and> obj_cnt s m \<le> 32"

lemma tables_ok_call:
  assumes "tables_ok m s"
  shows "tables_ok m (c_setup_call m r s)"
  using assms less_one_more(2)[of "pd_cnt s m" 16] less_one_more(2)[of "obj_cnt s m" 32]
  unfolding tables_ok_def by (cases r) simp_all

lemma tables_ok_calls: "tables_ok m s \<Longrightarrow> tables_ok m (fold (c_setup_call m) rs s)"
  by (induction rs arbitrary: s) (simp_all add: tables_ok_call)

lemma setup_call_result:
  assumes "tables_ok m s" "kind_ok r"
  shows "setup_call m r \<bullet> s \<lbrace> \<lambda>Res v t. v = (if accepts m r s then 1 else 0) \<and> t = c_setup_call m r s \<rbrace>"
  using assms unfolding tables_ok_def
  by (cases r) (auto intro!: runs_to_weaken[OF agentic_add_pd'_does] runs_to_weaken[OF agentic_add_object'_does]
      runs_to_weaken[OF agentic_set_badges'_does] split: exception_or_result_splits if_split_asm)

section \<open>The table\<close>

abbreviation row :: "lifted_globals \<Rightarrow> agentic_object_setup_C ptr \<Rightarrow> nat \<Rightarrow> agentic_object_setup_C" where
  "row s rows i \<equiv> heap_agentic_object_setup_C s (rows +\<^sub>p int i)"

definition rows_ok :: "lifted_globals \<Rightarrow> agentic_object_setup_C ptr \<Rightarrow> 32 word \<Rightarrow> bool" where
  "rows_ok s rows n \<equiv> \<forall>i < unat n. IS_VALID(agentic_object_setup_C) s (rows +\<^sub>p int i) \<and>
    named_kind (sint (agentic_object_setup_C.kind_C (row s rows i)))"

definition row_label :: "8 word \<Rightarrow> agentic_object_setup_C \<Rightarrow> 64 word" where
  "row_label labels r = (if labels \<noteq> 0 then agentic_object_setup_C.label_C r else 0)"

definition row_calls :: "8 word \<Rightarrow> nat \<Rightarrow> agentic_object_setup_C \<Rightarrow> setup_request list" where
  "row_calls labels i r = Add_Object (sint (agentic_object_setup_C.kind_C r)) (row_label labels r)
      (agentic_object_setup_C.clearance_C r) (agentic_object_setup_C.server_C r) #
    (if agentic_object_setup_C.badge_first_C r = 0 then []
     else [Set_Badges (of_nat i) (agentic_object_setup_C.badge_first_C r) (agentic_object_setup_C.badge_last_C r)])"

definition rows_calls :: "8 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> nat \<Rightarrow> setup_request list" where
  "rows_calls labels f n = concat (map (\<lambda>i. row_calls labels i (f i)) [0..<n])"

definition table_calls :: "8 word \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> 32 word \<Rightarrow> setup_request list" where
  "table_calls labels pds f n = replicate (unat pds) Add_PD @ rows_calls labels f (unat n)"

lemma rows_calls_simps [simp]:
  "rows_calls labels f 0 = []"
  "rows_calls labels f (Suc n) = rows_calls labels f n @ row_calls labels n (f n)"
  by (simp_all add: rows_calls_def)

lemma c_setup_call_rows [simp]:
  "heap_agentic_object_setup_C (c_setup_call m r s) = heap_agentic_object_setup_C s"
  "heap_typing (c_setup_call m r s) = heap_typing s"
  by (cases r; simp add: c_add_pd_def c_add_object_def c_set_badges_def)+

lemma c_setup_calls_rows [simp]:
  "heap_agentic_object_setup_C (fold (c_setup_call m) rs s) = heap_agentic_object_setup_C s"
  "heap_typing (fold (c_setup_call m) rs s) = heap_typing s"
  by (induction rs arbitrary: s) simp_all

lemma c_init_rows [simp]:
  "heap_agentic_object_setup_C (c_init m s) = heap_agentic_object_setup_C s"
  "heap_typing (c_init m s) = heap_typing s"
  by (simp_all add: c_init_def)

lemma rows_ok_frame:
  assumes "heap_agentic_object_setup_C t = heap_agentic_object_setup_C s" "heap_typing t = heap_typing s"
  shows "rows_ok t rows n = rows_ok s rows n"
  unfolding rows_ok_def by (simp add: assms)

lemma table_kinds:
  assumes "rows_ok s rows n"
  shows "\<forall>r \<in> set (table_calls labels pds (row s rows) n). kind_ok r"
  using assms unfolding table_calls_def rows_calls_def row_calls_def rows_ok_def by (auto split: if_split_asm)

section \<open>What the C code does with the table\<close>

lemma add_described'_does:
  assumes tab: "tables_ok m s" and valid: "IS_VALID(agentic_object_setup_C) s p"
    and kind: "named_kind (sint (agentic_object_setup_C.kind_C (heap_agentic_object_setup_C s p)))"
  shows "add_described' m p (of_nat i) labels \<bullet> s \<lbrace> \<lambda>Res r t.
    let cs = row_calls labels i (heap_agentic_object_setup_C s p) in
    t = fold (c_setup_call m) cs s \<and> (r \<noteq> 0 \<longleftrightarrow> all_accepted m cs s) \<rbrace>"
proof -
  let ?o = "heap_agentic_object_setup_C s p"
  let ?add = "\<lambda>l. Add_Object (sint (agentic_object_setup_C.kind_C ?o)) l
    (agentic_object_setup_C.clearance_C ?o) (agentic_object_setup_C.server_C ?o)"
  let ?set = "Set_Badges (of_nat i) (agentic_object_setup_C.badge_first_C ?o) (agentic_object_setup_C.badge_last_C ?o)"
  have add: "setup_call m (?add l) \<bullet> s
      \<lbrace> \<lambda>Res v t. v = (if accepts m (?add l) s then 1 else 0) \<and> t = c_setup_call m (?add l) s \<rbrace>" for l
    by (rule setup_call_result[OF tab]) (simp add: kind)
  have set: "setup_call m ?set \<bullet> (c_setup_call m (?add l) s)
      \<lbrace> \<lambda>Res v t. v = (if accepts m ?set (c_setup_call m (?add l) s) then 1 else 0) \<and>
        t = c_setup_call m ?set (c_setup_call m (?add l) s) \<rbrace>" for l
    by (rule setup_call_result[OF tables_ok_call[OF tab]]) simp
  show ?thesis
    unfolding add_described'_def
    supply add[unfolded setup_call.simps, runs_to_vcg] set[unfolded setup_call.simps, runs_to_vcg]
    supply c_setup_call.simps [simp del] accepts.simps [simp del]
    apply runs_to_vcg
    using valid by (auto simp: row_calls_def row_label_def Let_def)
qed

lemma count_up:
  fixes a n :: "32 word"
  assumes "a < n"
  shows "unat (a + 1) = Suc (unat a)" "a + 1 \<le> n" "unat n - Suc (unat a) < unat n - unat a"
  using assms by unat_arith+

theorem agentic_set_up'_does:
  assumes mv: "mon_valid s m" and rows: "rows_ok s rows n"
  shows "agentic_set_up' m pds rows n labels \<bullet> s \<lbrace> \<lambda>Res r t.
    let cs = table_calls labels pds (row s rows) n in
    t = fold (c_setup_call m) cs (c_init m s) \<and> (r \<noteq> 0 \<longleftrightarrow> all_accepted m cs (c_init m s)) \<rbrace>"
proof -
  let ?z = "c_init m s"
  define P where "P k = replicate k Add_PD" for k
  define Q where "Q k = replicate (unat pds) Add_PD @ rows_calls labels (row s rows) k" for k
  define after where "after cs ok t \<longleftrightarrow> t = fold (c_setup_call m) cs ?z \<and> ((ok :: 8 word) \<noteq> 0 \<longleftrightarrow> all_accepted m cs ?z)"
    for cs ok t
  have z: "tables_ok m ?z" using mv unfolding tables_ok_def by simp
  have P: "P 0 = []" "P (Suc k) = P k @ [Add_PD]" "P (unat pds) = Q 0" for k
    by (simp_all add: P_def Q_def replicate_append_same)
  have Q: "Q (Suc k) = Q k @ row_calls labels k (row s rows k)" "Q (unat n) = table_calls labels pds (row s rows) n" for k
    by (simp_all add: Q_def table_calls_def)
  have tab: "tables_ok m t" if "after cs ok t" for cs ok t
    using that tables_ok_calls[OF z] unfolding after_def by blast
  have pd: "agentic_add_pd' m \<bullet> t \<lbrace> \<lambda>Res r t'. after (P (unat a + 1)) (if r = 0 then 0 else ok) t' \<rbrace>"
    if "after (P (unat a)) ok t" for a :: "32 word" and ok t
    by (rule runs_to_weaken[OF setup_call_result[OF tab[OF that], of Add_PD, simplified setup_call.simps]])
      (use that in \<open>auto simp: after_def P simp del: c_setup_call.simps accepts.simps split: exception_or_result_splits\<close>)
  have ob: "add_described' m (rows +\<^sub>p uint a) a labels \<bullet> t
      \<lbrace> \<lambda>Res r t'. after (Q (unat a + 1)) (if r = 0 then 0 else ok) t' \<rbrace>"
    if t: "after (Q (unat a)) ok t" and a: "a < n" for a ok t
  proof -
    have h: "heap_agentic_object_setup_C t = heap_agentic_object_setup_C s" "heap_typing t = heap_typing s"
      using t unfolding after_def by simp_all
    have "unat a < unat n" using a by (simp add: word_less_nat_alt)
    then have r: "IS_VALID(agentic_object_setup_C) t (rows +\<^sub>p int (unat a))"
      "named_kind (sint (agentic_object_setup_C.kind_C (row t rows (unat a))))"
      using rows unfolding rows_ok_def h by blast+
    show ?thesis
      using add_described'_does[OF tab[OF t] r, of "unat a" labels]
      by (auto elim!: runs_to_weaken simp: h after_def Q Let_def t[unfolded after_def] split: exception_or_result_splits)
  qed
  show ?thesis
    unfolding agentic_set_up'_def Let_def after_def[symmetric] Q(2)[symmetric]
    supply agentic_init'_does[OF mv, runs_to_vcg]
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_res[where R="measure (\<lambda>((_, a), _). unat pds - unat a)"
        and I="\<lambda>(ok, a) t. a \<le> pds \<and> after (P (unat a)) ok t"])
    subgoal for a t
      apply (cases a)
      apply clarsimp
      supply pd[runs_to_vcg]
      apply runs_to_vcg
      apply (auto simp: count_up)
      done
    subgoal for a t
      apply (cases a)
      apply clarsimp
      apply runs_to_vcg
      apply (rule runs_to_whileLoop_res[where R="measure (\<lambda>((a, _), _). unat n - unat a)"
          and I="\<lambda>(a, ok) t. a \<le> n \<and> after (Q (unat a)) ok t"])
      subgoal for a t
        apply (cases a)
        apply clarsimp
        supply ob[runs_to_vcg]
        apply runs_to_vcg
        apply (auto simp: count_up)
        done
      subgoal for a t by (cases a) (auto intro: ccontr dest: order.not_eq_order_implies_strict)
      subgoal by (rule wf_measure)
      subgoal by (auto simp: P)
      done
    subgoal by (rule wf_measure)
    subgoal by (auto simp: P after_def)
    done
qed

section \<open>The tables that an accepted set-up leaves\<close>

text \<open>
  The boot task stops the system unless @{const agentic_set_up'} returns true. Then the monitor has
  exactly the domains and objects of the table, and no badge has been used.
\<close>

definition holds_row :: "8 word \<Rightarrow> agentic_object_setup_C \<Rightarrow> agentic_object_C \<Rightarrow> bool" where
  "holds_row labels r ob \<equiv> kind_C ob = agentic_object_setup_C.kind_C r \<and> label_C ob = row_label labels r \<and>
    clearance_C ob = (if agentic_object_setup_C.kind_C r = AGENTIC_KIND_SANITISER then -1 else agentic_object_setup_C.clearance_C r) \<and>
    server_C ob = agentic_object_setup_C.server_C r \<and>
    badge_range (badge_first_C ob) (badge_last_C ob) =
      badge_range (agentic_object_setup_C.badge_first_C r) (agentic_object_setup_C.badge_last_C r)"

definition holds_rows :: "agentic_monitor_C ptr \<Rightarrow> 8 word \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> nat \<Rightarrow>
    lifted_globals \<Rightarrow> bool" where
  "holds_rows m labels pds f n t \<equiv> pd_cnt t m = pds \<and> n \<le> 32 \<and> obj_cnt t m = of_nat n \<and>
    (\<forall>i < n. holds_row labels (f i) (get_c_obj t m (of_nat i))) \<and>
    (\<forall>ob < 32. (\<forall>b < 256. badge_used_C (get_c_obj t m ob).[b] = 0) \<and>
      (of_nat n \<le> ob \<longrightarrow> badge_first_C (get_c_obj t m ob) = 0))"

lemma added_domains:
  assumes "all_accepted m (replicate k Add_PD) s" "pd_cnt s m = 0" "obj_cnt s m = 0"
  shows "k \<le> 16 \<and> pd_cnt (fold (c_setup_call m) (replicate k Add_PD) s) m = of_nat k \<and>
    obj_cnt (fold (c_setup_call m) (replicate k Add_PD) s) m = 0"
  using assms
proof (induction k)
  case (Suc k)
  let ?t = "fold (c_setup_call m) (replicate k Add_PD) s"
  have split: "replicate (Suc k) Add_PD = replicate k Add_PD @ [Add_PD]" by (simp add: replicate_append_same)
  have IH: "k \<le> 16" "pd_cnt ?t m = of_nat k" "obj_cnt ?t m = 0" and lt: "pd_cnt ?t m < 16"
    using Suc unfolding split by simp_all
  have "k \<noteq> 16"
  proof
    assume "k = 16"
    then have "(of_nat k :: 32 word) = 16" by simp
    then show False using lt IH(2) by (metis less_irrefl)
  qed
  then have "k < 16" using IH(1) by linarith
  then show ?case unfolding split using IH lt by simp
qed simp

lemma holds_rows_step:
  assumes t: "holds_rows m labels pds f n t" and acc: "all_accepted m (row_calls labels n (f n)) t"
  shows "holds_rows m labels pds f (Suc n) (fold (c_setup_call m) (row_calls labels n (f n)) t)"
proof -
  let ?r = "f n" and ?w = "fold (c_setup_call m) (row_calls labels n (f n)) t"
  let ?new = "c_new_object (agentic_object_setup_C.kind_C ?r) (row_label labels ?r)
    (agentic_object_setup_C.clearance_C ?r) (agentic_object_setup_C.server_C ?r) (get_c_obj t m (of_nat n))"
  let ?u = "c_add_object m (agentic_object_setup_C.kind_C ?r) (row_label labels ?r)
    (agentic_object_setup_C.clearance_C ?r) (agentic_object_setup_C.server_C ?r) t"
  let ?lo = "agentic_object_setup_C.badge_first_C ?r" and ?hi = "agentic_object_setup_C.badge_last_C ?r"
  have cnt: "pd_cnt t m = pds" "obj_cnt t m = of_nat n" "n \<le> 32" and room: "obj_cnt t m < 32"
    and srv: "known_server m t (agentic_object_setup_C.server_C ?r)"
    using t acc unfolding holds_rows_def row_calls_def by simp_all
  have old: "holds_row labels (f i) (get_c_obj t m (of_nat i))" if "i < n" for i
    using t that unfolding holds_rows_def by blast
  have blank: "badge_used_C (get_c_obj t m ob).[b] = 0" "of_nat n \<le> ob \<Longrightarrow> badge_first_C (get_c_obj t m ob) = 0"
    if "ob < 32" "b < 256" for ob b using t that unfolding holds_rows_def by blast+
  have n: "n < 32" using room cnt by (cases "n = 32") auto
  have n32: "(of_nat n :: 32 word) < 32" using room cnt by simp
  have lt: "(of_nat i :: 32 word) < 32" and eq: "(of_nat i :: 32 word) = of_nat n \<longleftrightarrow> i = n" if "i < Suc n" for i
  proof -
    have u: "unat (of_nat i :: 32 word) = i" "unat (of_nat n :: 32 word) = n"
      using that n by (simp_all add: unat_of_nat_eq)
    show "(of_nat i :: 32 word) < 32" unfolding word_less_nat_alt u using that n by simp
    show "(of_nat i :: 32 word) = of_nat n \<longleftrightarrow> i = n" using u by metis
  qed
  have beyond: "of_nat n \<le> ob \<and> ob \<noteq> of_nat n" if "of_nat (Suc n) \<le> ob" for ob :: "32 word"
    using that less_one_more(1)[OF n32 order_refl, of ob] by (auto simp: not_less[symmetric] add.commute)
  have first: "badge_first_C (get_c_obj t m (of_nat n)) = 0" using blank(2)[OF n32, of 0] by simp
  have add: "c_setup_call m (Add_Object (sint (agentic_object_setup_C.kind_C ?r)) (row_label labels ?r)
      (agentic_object_setup_C.clearance_C ?r) (agentic_object_setup_C.server_C ?r)) t = ?u"
    using room srv by simp
  have u: "get_c_obj ?u m ob = (if ob = of_nat n then ?new else get_c_obj t m ob)" if "ob < 32" for ob
    using c_add_object_objs[OF room that] cnt(2) by simp
  obtain new where new: "holds_row labels ?r new" "badge_used_C new = badge_used_C (get_c_obj t m (of_nat n))"
    and w: "pd_cnt ?w m = pds" "obj_cnt ?w m = of_nat n + 1"
      "\<And>ob. ob < 32 \<Longrightarrow> get_c_obj ?w m ob = (if ob = of_nat n then new else get_c_obj t m ob)"
  proof (cases "?lo = 0")
    case True
    then have w: "?w = ?u" using add unfolding row_calls_def by (simp del: c_setup_call.simps)
    show ?thesis
      by (rule that[of ?new]) (use u True first cnt in \<open>simp_all add: w holds_row_def c_new_object_def\<close>)
  next
    case False
    have ok: "badges_ok m ?u (of_nat n) ?lo ?hi" using acc False add unfolding row_calls_def by (simp del: c_setup_call.simps)
    then have w: "?w = c_set_badges m (of_nat n) ?lo ?hi ?u" using add False unfolding row_calls_def
      by (simp del: c_setup_call.simps(1,2))
    show ?thesis
      by (rule that[of "badge_last_C_update (\<lambda>_. ?hi) (badge_first_C_update (\<lambda>_. ?lo) ?new)"])
        (use u n32 cnt in \<open>simp_all add: w holds_row_def c_new_object_def c_set_badges_objs\<close>)
  qed
  show ?thesis
    unfolding holds_rows_def
  proof (intro conjI allI impI)
    show "holds_row labels (f i) (get_c_obj ?w m (of_nat i))" if "i < Suc n" for i
      using w(3)[OF lt[OF that]] eq[OF that] new(1) old[of i] that by (cases "i = n") auto
    show "badge_used_C (get_c_obj ?w m ob).[b] = 0" if "ob < 32" "b < 256" for ob b
      using w(3)[OF that(1)] new(2) blank(1)[OF _ that(2)] that(1) n32 by simp
    show "badge_first_C (get_c_obj ?w m ob) = 0" if "ob < 32" "of_nat (Suc n) \<le> ob" for ob
      using w(3)[OF that(1)] beyond[OF that(2)] blank(2)[OF that(1), of 0] by simp
  qed (use w n in simp_all)
qed

lemma accepted_tables:
  assumes start: "zeroed cfg m s" and acc: "all_accepted m (table_calls labels pds f n) (c_init m s)"
  shows "pds \<le> 16 \<and> holds_rows m labels pds f (unat n) (fold (c_setup_call m) (table_calls labels pds f n) (c_init m s))"
proof -
  let ?t = "fold (c_setup_call m) (replicate (unat pds) Add_PD) (c_init m s)"
  have d: "unat pds \<le> 16" "pd_cnt ?t m = pds" "obj_cnt ?t m = 0"
    using added_domains[of m "unat pds" "c_init m s"] acc unfolding table_calls_def by simp_all
  have "holds_rows m labels pds f k (fold (c_setup_call m) (rows_calls labels f k) ?t)"
    if "all_accepted m (rows_calls labels f k) ?t" for k
    using that
  proof (induction k)
    case 0
    have "heap_agentic_object_C (fold (c_setup_call m) (replicate k Add_PD) u) = heap_agentic_object_C u" for k u
      by (induction k arbitrary: u) simp_all
    then have "heap_agentic_object_C ?t = heap_agentic_object_C s" by simp
    then show ?case using d start by (simp add: holds_rows_def zeroed_def unused_obj_def del: fold_replicate)
  next
    case (Suc k)
    then show ?case using holds_rows_step[of m labels pds f k] by simp
  qed
  then show ?thesis using acc d(1) unfolding table_calls_def by (simp add: word_le_nat_alt)
qed

section \<open>The monitor starts in a state that the proofs describe\<close>

text \<open>What the boot task has to ensure before the monitor waits, in terms of the table (compare @{const ready_plat}).\<close>

definition ready_table :: "32 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> bool" where
  "ready_table pds f n ps \<equiv> (\<forall>pd < pds. plat_running ps pd) \<and>
    (\<forall>i < unat n. plat_queue ps (of_nat i) = [] \<and> plat_inflight ps (of_nat i) = [] \<and>
      (\<forall>pd < pds. agentic_object_setup_C.kind_C (f i) = AGENTIC_KIND_BUFFER \<and>
        pd \<noteq> agentic_object_setup_C.server_C (f i) \<longrightarrow> plat_access ps (of_nat i) pd = 0))"

lemma ready_table_plat:
  assumes t: "holds_rows m labels pds f (unat n) t" and ps: "ready_table pds f n ps"
    and kinds: "\<And>i. i < unat n \<Longrightarrow> named_kind (sint (agentic_object_setup_C.kind_C (f i)))"
  shows "ready_plat m t ps"
proof -
  have cnt: "pd_cnt t m = pds" "obj_cnt t m = n" using t unfolding holds_rows_def by simp_all
  have at: "kind_C (get_c_obj t m x) = agentic_object_setup_C.kind_C (f (unat x))"
    "server_C (get_c_obj t m x) = agentic_object_setup_C.server_C (f (unat x))"
    "plat_queue ps x = [] \<and> plat_inflight ps x = [] \<and> (\<forall>pd < pds. agentic_object_setup_C.kind_C (f (unat x)) =
      AGENTIC_KIND_BUFFER \<and> pd \<noteq> agentic_object_setup_C.server_C (f (unat x)) \<longrightarrow> plat_access ps x pd = 0)"
    "named_kind (sint (agentic_object_setup_C.kind_C (f (unat x))))" if "x < n" for x
  proof -
    have "unat x < unat n" using that by (simp add: word_less_nat_alt)
    then show "kind_C (get_c_obj t m x) = agentic_object_setup_C.kind_C (f (unat x))"
      "server_C (get_c_obj t m x) = agentic_object_setup_C.server_C (f (unat x))"
      "plat_queue ps x = [] \<and> plat_inflight ps x = [] \<and> (\<forall>pd < pds. agentic_object_setup_C.kind_C (f (unat x)) =
        AGENTIC_KIND_BUFFER \<and> pd \<noteq> agentic_object_setup_C.server_C (f (unat x)) \<longrightarrow> plat_access ps x pd = 0)"
      "named_kind (sint (agentic_object_setup_C.kind_C (f (unat x))))"
      using t ps kinds unfolding holds_rows_def ready_table_def holds_row_def by (auto dest!: spec[of _ "unat x"])
  qed
  have buffer: "to_kind k = Buffer \<longleftrightarrow> k = AGENTIC_KIND_BUFFER" if "named_kind (sint k)" for k
    using that unfolding named_kind_def by (auto simp: to_kind_def)
  show ?thesis
    unfolding ready_plat_def cnt using at ps buffer unfolding ready_table_def by auto
qed

theorem set_up_establishes_state_rel:
  assumes start: "zeroed cfg m s" and rows: "rows_ok s rows n"
  shows "agentic_set_up' m pds rows n labels \<bullet> s \<lbrace> \<lambda>Res r t. r \<noteq> 0 \<longrightarrow>
    holds_rows m labels pds (row s rows) (unat n) t \<and> phantom_machine_state_'' t = phantom_machine_state_'' s \<and>
    (\<forall>ps. ready_table pds (row s rows) n ps \<longrightarrow> (\<exists>st. set_up st \<and> state_rel cfg m (put_plat ps t) st)) \<rbrace>"
proof -
  let ?cs = "table_calls labels pds (row s rows) n"
  let ?t = "fold (c_setup_call m) ?cs (c_init m s)"
  have mv: "mon_valid s m" using start unfolding zeroed_def by blast
  have from_calls: "phantom_machine_state_'' ?t = phantom_machine_state_'' s \<and>
      (\<forall>ps. ready_plat m ?t ps \<longrightarrow> (\<exists>st. set_up st \<and> state_rel cfg m (put_plat ps ?t) st))"
    using start_state_rel[OF start table_kinds[OF rows]] by blast
  have kinds: "named_kind (sint (agentic_object_setup_C.kind_C (row s rows i)))" if "i < unat n" for i
    using rows that unfolding rows_ok_def by blast
  show ?thesis
    by (rule runs_to_weaken[OF agentic_set_up'_does[OF mv rows]])
      (use from_calls accepted_tables[OF start, of labels pds "row s rows" n] ready_table_plat[OF _ _ kinds] in
        \<open>auto simp: Let_def split: exception_or_result_splits\<close>)
qed

text \<open>From then on, whatever the platform calls return, a domain that can run holds only what its taint allows.\<close>

theorem set_up_within_taint:
  assumes start: "zeroed cfg m s" and rows: "rows_ok s rows n"
  shows "agentic_set_up' m pds rows n labels \<bullet> s \<lbrace> \<lambda>Res r t. r \<noteq> 0 \<longrightarrow>
    (\<forall>ps rs. ready_table pds (row s rows) n ps \<longrightarrow> request_calls m rs \<bullet> (put_plat ps t) \<lbrace> \<lambda>Res _ u. \<forall>pd < pd_cnt u m.
      (failed_C (get_c_pd u m pd) = 0 \<longrightarrow> within_taint m u pd) \<and>
      (plat_can_stop ps \<and> plat_running (phantom_machine_state_'' u) pd \<longrightarrow> within_taint m u pd) \<rbrace>) \<rbrace>"
proof -
  have run: "request_calls m rs \<bullet> (put_plat ps t) \<lbrace> \<lambda>Res _ u. \<forall>pd < pd_cnt u m.
      (failed_C (get_c_pd u m pd) = 0 \<longrightarrow> within_taint m u pd) \<and>
      (plat_can_stop ps \<and> plat_running (phantom_machine_state_'' u) pd \<longrightarrow> within_taint m u pd) \<rbrace>"
    if "state_rel cfg m (put_plat ps t) st" for ps t st rs
    using requests_within_taint[OF that, of rs] by simp
  show ?thesis
    by (rule runs_to_weaken[OF set_up_establishes_state_rel[OF start rows]])
      (use run in \<open>auto split: exception_or_result_splits\<close>)
qed

section \<open>The assumptions can be met\<close>

text \<open>
  A table with a buffer, which the badges 1 to 8 select and nothing with a label may write to, and a sanitiser. The second of two domains
  serves both. The C code accepts the table. It also accepts it with a third row, a tool that takes
  data with any label and carries none. The confidentiality theorems do not allow that (\<open>tight_config\<close>).
\<close>

abbreviation t_rows :: "agentic_object_setup_C ptr" where
  "t_rows \<equiv> PTR(agentic_object_setup_C) 0x1000"

definition t_state :: lifted_globals where
  "t_state \<equiv> z_c_state\<lparr>
    heap_typing := ptr_force_type w_mon (ptr_force_type (t_rows +\<^sub>p 2) (ptr_force_type (t_rows +\<^sub>p 1) (ptr_force_type t_rows undefined))),
    heap_agentic_object_setup_C := \<lambda>p. if p = t_rows then agentic_object_setup_C AGENTIC_KIND_BUFFER 1 0 1 1 8
      else if p = t_rows +\<^sub>p 1 then agentic_object_setup_C AGENTIC_KIND_SANITISER 0 0 1 0 0
      else agentic_object_setup_C AGENTIC_KIND_TOOL 0 (-1) 0xFFFFFFFF 0 0\<rparr>"

lemma below:
  fixes a :: addr
  assumes "x \<in> {a ..+ n}" "unat a + n \<le> 2 ^ 64"
  shows "unat a \<le> unat x \<and> unat x < unat a + n"
proof -
  obtain k where k: "x = a + of_nat k" "k < n" using assms(1) unfolding intvl_def by auto
  then have "unat x = unat a + k" using assms(2) by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
  then show ?thesis using k(2) by simp
qed

lemma t_row_valid:
  assumes "p \<in> {t_rows, t_rows +\<^sub>p 1, t_rows +\<^sub>p 2}"
  shows "IS_VALID(agentic_object_setup_C) t_state p"
proof -
  let ?u = "typ_uinfo_t TYPE(agentic_object_setup_C)"
  have size: "size_td ?u = 40" by (simp flip: size_of_def)
  have wf: "wf_size_desc ?u" by simp
  have at: "unat (ptr_val t_rows) = 0x1000" "unat (ptr_val (t_rows +\<^sub>p 1)) = 0x1028" "unat (ptr_val (t_rows +\<^sub>p 2)) = 0x1050"
    "unat (ptr_val w_mon) = 0x10000"
    by (simp_all add: ptr_add_def)
  have apart: "disjnt {a ..+ size_td ?u} {b ..+ k}"
    if "unat a + 40 \<le> unat b" "unat b + k \<le> 2 ^ 64" for a b :: addr and k
    unfolding disjnt_iff size
  proof (intro allI notI)
    fix x assume x: "x \<in> {a ..+ 40} \<and> x \<in> {b ..+ k}"
    show False using below[OF conjunct1[OF x]] below[OF conjunct2[OF x] that(2)] that by simp
  qed
  have p: "unat (ptr_val p) \<ge> 0x1000" "unat (ptr_val p) \<le> 0x1050" using assms at by auto
  have mon: "disjnt {ptr_val p ..+ size_td ?u} (ptr_span w_mon)" by (rule apart) (use p at in simp_all)
  have two: "disjnt {ptr_val t_rows ..+ size_td ?u} (ptr_span (t_rows +\<^sub>p 1))"
    "disjnt {ptr_val t_rows ..+ size_td ?u} (ptr_span (t_rows +\<^sub>p 2))"
    "disjnt {ptr_val (t_rows +\<^sub>p 1) ..+ size_td ?u} (ptr_span (t_rows +\<^sub>p 2))"
    by (rule apart; use at in simp)+
  have foot: "valid_root_footprint (heap_typing t_state) (ptr_val p) ?u"
    using assms mon two by (auto simp: t_state_def valid_root_footprint_ptr_force_type_iff[OF wf])
  have guard: "c_guard p"
    unfolding c_guard_def c_null_guard_def ptr_aligned_def
  proof
    show "align_of TYPE(agentic_object_setup_C) dvd unat (ptr_val p)" using assms at by auto
    show "0 \<notin> {ptr_val p ..+ size_of TYPE(agentic_object_setup_C)}"
      using below[of 0 "ptr_val p" 40] p by auto
  qed
  show ?thesis
    by (rule core.root_ptr_valid_ptr_valid) (use foot guard in \<open>simp add: root_ptr_valid_def\<close>)
qed

lemma t_table:
  shows "zeroed w_cfg w_mon t_state" and "rows_ok t_state t_rows 2" and "rows_ok t_state t_rows 3"
    and "row t_state t_rows 0 = agentic_object_setup_C AGENTIC_KIND_BUFFER 1 0 1 1 8"
    and "row t_state t_rows 1 = agentic_object_setup_C AGENTIC_KIND_SANITISER 0 0 1 0 0"
    and "row t_state t_rows 2 = agentic_object_setup_C AGENTIC_KIND_TOOL 0 (-1) 0xFFFFFFFF 0 0"
    and "ready_table 2 (row t_state t_rows) 2 z_ready"
    and "all_accepted w_mon (table_calls 1 2 (row t_state t_rows) 2) (c_init w_mon t_state)"
    and "all_accepted w_mon (table_calls 1 2 (row t_state t_rows) 3) (c_init w_mon t_state)"
proof -
  have two: "(\<forall>i < unat (2 :: 32 word). P i) \<longleftrightarrow> P 0 \<and> P 1" for P by (auto simp: less_2_cases_iff)
  have three: "(\<forall>i < unat (3 :: 32 word). P i) \<longleftrightarrow> P 0 \<and> P 1 \<and> P 2" for P
  proof -
    have "unat (3 :: 32 word) = 3" by simp
    moreover have "(\<forall>i < 3. P i) \<longleftrightarrow> P 0 \<and> P 1 \<and> P 2" by (auto simp: numeral_3_eq_3 less_Suc_eq numeral_2_eq_2)
    ultimately show ?thesis by (simp only:)
  qed
  show r0: "row t_state t_rows 0 = agentic_object_setup_C AGENTIC_KIND_BUFFER 1 0 1 1 8"
    and r1: "row t_state t_rows 1 = agentic_object_setup_C AGENTIC_KIND_SANITISER 0 0 1 0 0"
    and r2: "row t_state t_rows 2 = agentic_object_setup_C AGENTIC_KIND_TOOL 0 (-1) 0xFFFFFFFF 0 0"
    by (simp_all add: t_state_def ptr_add_def)
  have mv: "mon_valid t_state w_mon" by (rule w_mon_valid) (simp add: t_state_def)
  show "zeroed w_cfg w_mon t_state"
    using z_zeroed mv unfolding zeroed_def by (simp add: t_state_def heap_agentic_pd_C_def)
  show "rows_ok t_state t_rows 2"
    unfolding rows_ok_def two r0 r1 using t_row_valid by (simp add: named_kind_def)
  show "rows_ok t_state t_rows 3"
    unfolding rows_ok_def three r0 r1 r2 using t_row_valid by (simp add: named_kind_def)
  show "ready_table 2 (row t_state t_rows) 2 z_ready"
    unfolding ready_table_def two r0 r1 by (simp add: z_ready_def z_plat_def)
  let ?c = "c_add_pd w_mon (c_add_pd w_mon (c_init w_mon t_state))"
  have nat: "unat (2 :: 32 word) = Suc (Suc 0)" "unat (3 :: 32 word) = Suc (Suc (Suc 0))" "[0..<Suc (Suc 0)] = [0, 1]"
    "[0..<Suc (Suc (Suc 0))] = [0, 1, 2]"
    by simp_all
  have calls: "table_calls 1 2 (row t_state t_rows) 2 = [Add_PD, Add_PD, Add_Object (sint AGENTIC_KIND_BUFFER) 1 0 1,
      Set_Badges 0 1 8, Add_Object (sint AGENTIC_KIND_SANITISER) 0 0 1]"
    "table_calls 1 2 (row t_state t_rows) 3 = [Add_PD, Add_PD, Add_Object (sint AGENTIC_KIND_BUFFER) 1 0 1,
      Set_Badges 0 1 8, Add_Object (sint AGENTIC_KIND_SANITISER) 0 0 1, Add_Object (sint AGENTIC_KIND_TOOL) 0 (-1) 0xFFFFFFFF]"
    unfolding table_calls_def rows_calls_def nat list.map r0 r1 r2 by (simp_all add: row_calls_def row_label_def)
  have "get_c_obj (c_add_object w_mon AGENTIC_KIND_BUFFER 1 0 1 ?c) w_mon 0 =
      c_new_object AGENTIC_KIND_BUFFER 1 0 1 (get_c_obj ?c w_mon 0)"
    by (subst c_add_object_objs) simp_all
  then have "badges_ok w_mon (c_add_object w_mon AGENTIC_KIND_BUFFER 1 0 1 ?c) 0 1 8"
    unfolding badges_ok_def by (simp only:) (simp add: c_new_object_def)
  then show "all_accepted w_mon (table_calls 1 2 (row t_state t_rows) 2) (c_init w_mon t_state)"
    "all_accepted w_mon (table_calls 1 2 (row t_state t_rows) 3) (c_init w_mon t_state)"
    unfolding calls by (simp_all add: known_server_def)
qed

theorem set_up_witness:
  "\<exists>cfg m s rows ps. zeroed cfg m s \<and> rows_ok s rows 2 \<and> ready_table 2 (row s rows) 2 ps \<and> plat_access ps 0 1 \<noteq> 0 \<and>
    (agentic_set_up' m 2 rows 2 1 \<bullet> s \<lbrace> \<lambda>Res r t. r \<noteq> 0 \<and> pd_cnt t m = 2 \<and> obj_cnt t m = 2 \<and>
      (\<exists>st. set_up st \<and> state_rel cfg m (put_plat ps t) st) \<rbrace>)"
proof -
  have mv: "mon_valid t_state w_mon" using t_table(1) unfolding zeroed_def by blast
  note z = t_table(1) and rows = t_table(2) and ready = t_table(7) and acc = t_table(8)
  have holds: "pd_cnt t w_mon = 2 \<and> obj_cnt t w_mon = 2" if "holds_rows w_mon 1 2 f (unat (2 :: 32 word)) t" for f t
    using that unfolding holds_rows_def by simp
  have "agentic_set_up' w_mon 2 t_rows 2 1 \<bullet> t_state \<lbrace> \<lambda>Res r t. r \<noteq> 0 \<and> pd_cnt t w_mon = 2 \<and> obj_cnt t w_mon = 2 \<and>
      (\<exists>st. set_up st \<and> state_rel w_cfg w_mon (put_plat z_ready t) st) \<rbrace>"
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF agentic_set_up'_does[OF mv rows, of 2 1] set_up_establishes_state_rel[OF z rows, of 2 1]]]])
      (use acc ready holds in \<open>auto simp: Let_def split: exception_or_result_splits\<close>)
  moreover have "plat_access z_ready 0 1 \<noteq> 0" by (simp add: z_ready_def)
  ultimately show ?thesis using z rows ready by blast
qed

end

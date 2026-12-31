(*
 * What the main loop of every tool server does (sandbox/tools/common/main.c): which calls it makes to the
 * kernel, that each message gets one answer or is held, and that the monitor is told that a clean-up
 * worked only after it was done.
 *)

theory Agentic_Server_Turns
  imports Agentic_Requests
begin

context any_tool_global_addresses begin

section \<open>What stays true while a server runs\<close>

abbreviation tool where "tool \<equiv> agentic_this_tool_'"
abbreviation outside where "outside s \<equiv> phantom_machine_state_' s"
abbreviation unused :: "globals \<Rightarrow> 64 word set" where "unused s \<equiv> stack_free (hrs_htd (t_hrs_' s))"

text \<open>\<open>own_data\<close>: the memory in which the server keeps its table of functions and its record of the clients.\<close>

definition own_data :: "64 word set" where "own_data = ptr_span tool \<union> ptr_span sessions_'"

definition good :: "globals \<Rightarrow> bool" where
  "good s \<longleftrightarrow> table s tool \<and> has_handler s tool \<and> wake_C (h_val (mem s) tool) \<in> {NULL, any_tool.any_wake}
     \<and> tick_C (h_val (mem s) tool) \<in> {NULL, any_tool.any_tick} \<and> own_data \<subseteq> own (outside s) \<and> ptr_span tool \<inter> ptr_span sessions_' = {}
     \<and> own_data \<inter> unused s = {}"

text \<open>\<open>moved A C s t\<close>: between \<open>s\<close> and \<open>t\<close> the tool was asked \<open>A\<close> and the kernel \<open>C\<close>.\<close>

definition moved :: "asked list \<Rightarrow> server_call list \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "moved A C s t \<longleftrightarrow> asked (outside t) = asked (outside s) @ A \<and> calls (outside t) = calls (outside s) @ C
     \<and> fixed (outside t) = fixed (outside s) \<and> own (outside t) = own (outside s) \<and> unused t = unused s
     \<and> (\<forall>a \<in> ptr_span tool. mem t a = mem s a)"

lemma moved_good: "moved A C s t \<Longrightarrow> good s \<Longrightarrow> good t"
proof -
  assume m: "moved A C s t" and g: "good s"
  have "h_val (mem t) tool = h_val (mem s) tool" by (rule h_val_same) (use m in \<open>auto simp: moved_def\<close>)
  then show "good t" using m g unfolding moved_def good_def table_def has_handler_def by auto
qed

lemma moved_refl [simp]: "moved [] [] s s" by (simp add: moved_def)

lemma moved_trans: "moved A C s t \<Longrightarrow> moved A' C' t u \<Longrightarrow> moved (A @ A') (C @ C') s u"
  unfolding moved_def by simp

lemma moved_mem:
  "(\<forall>a \<in> ptr_span tool. m a = mem s a) \<Longrightarrow> moved [] [] s (t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s)"
  by (simp add: moved_def hrs_mem_update)

lemma sessions_same: "(\<And>a. a \<in> ptr_span sessions_' \<Longrightarrow> mem t a = mem s a) \<Longrightarrow> session t b = session s b"
  unfolding session_def using h_val_same[of sessions_' "mem t" "mem s"] by simp

section \<open>The kernel\<close>

definition words :: "(int \<Rightarrow> 64 word) \<Rightarrow> 64 word list" where "words m = map m [0..3]"

lemma kernel_moves:
  assumes "t \<in> kernel_runs c s" "good s"
  shows "moved [] [c (message (outside s))] s t \<and> (\<forall>b. session t b = session s b)"
proof -
  obtain m where m: "\<forall>x \<in> own (outside s). m x = mem s x" "t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m))
       (phantom_machine_state_'_update (\<lambda>p. p\<lparr>calls := calls p @ [c (message p)]\<rparr>) s)"
    using assms(1) unfolding kernel_runs_def by blast
  have "\<forall>x \<in> own_data. mem t x = mem s x" using m assms(2) unfolding good_def by (auto simp: hrs_mem_update)
  then show ?thesis unfolding moved_def own_data_def using m(2) by (auto intro!: sessions_same)
qed

definition asks_kernel where
  "asks_kernel c s t \<longleftrightarrow> moved [] [c] s t \<and> (\<forall>b. session t b = session s b)"

lemma asks_good: "asks_kernel c s t \<Longrightarrow> good s \<Longrightarrow> good t"
  unfolding asks_kernel_def using moved_good by blast

lemma kernel_c [runs_to_vcg]:
  assumes "good s"
  shows "seL4_Recv' e p \<bullet> s \<lbrace>\<lambda>Res _ t. asks_kernel (Receives e) s t\<rbrace>"
    "seL4_ReplyRecv' e i p \<bullet> s \<lbrace>\<lambda>Res _ t. asks_kernel (Replies_Receives e (info_word i) (words (message (outside s)))) s t\<rbrace>"
    "seL4_Send' e i \<bullet> s \<lbrace>\<lambda>Res _ t. asks_kernel (Sends e (info_word i) (words (message (outside s)))) s t\<rbrace>"
    "seL4_CNode_Delete' root n depth \<bullet> s \<lbrace>\<lambda>Res r t. asks_kernel (Deletes root n depth (r = 0)) s t\<rbrace>"
    "seL4_CNode_SaveCaller' root n depth \<bullet> s \<lbrace>\<lambda>Res r t. asks_kernel (Saves_Caller root n depth (r = 0)) s t\<rbrace>"
  unfolding seL4_Recv'_def seL4_ReplyRecv'_def seL4_Send'_def seL4_CNode_Delete'_def seL4_CNode_SaveCaller'_def asks_kernel_def words_def
  using kernel_moves[OF _ assms] by (auto simp: runs_to_iff)

lemma get_register_c [runs_to_vcg]: "seL4_GetMR' i \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding seL4_GetMR'_def by (auto simp: runs_to_iff)

definition reply_words :: "agentic_tool_reply_C \<Rightarrow> 64 word list" where
  "reply_words r = [SCAST(32 signed \<rightarrow> 64) (agentic_tool_reply_C.status_C r), agentic_tool_reply_C.length_C r, label_C r, value_C r]"

lemma ucast_is_0: "UCAST(8 \<rightarrow> 64) w = 0 \<longleftrightarrow> w = 0"
proof
  assume "UCAST(8 \<rightarrow> 64) w = 0"
  then have "UCAST(64 \<rightarrow> 8) (UCAST(8 \<rightarrow> 64) w) = 0" by simp
  then show "w = 0" by (simp add: ucast_down_ucast_id is_down)
qed simp

lemma scast_eq_four: "SCAST(32 signed \<rightarrow> 64) w = 4 \<longleftrightarrow> w = 4"
proof
  assume "SCAST(32 signed \<rightarrow> 64) w = 4"
  then have "SCAST(64 \<rightarrow> 32 signed) (SCAST(32 signed \<rightarrow> 64) w) = SCAST(64 \<rightarrow> 32 signed) 4" by simp
  then show "w = 4" by (simp add: scast_down_scast_id is_down)
qed simp

lemma set_message_c [runs_to_vcg]:
  "set_message' r \<bullet> s \<lbrace>\<lambda>Res i t. moved [] [] s t \<and> mem t = mem s \<and> info_word i = 4 \<and> words (message (outside t)) = reply_words r\<rbrace>"
proof -
  have "[0..3] = [0, 1, 2, 3 :: int]" by (simp add: upto_rec1)
  then show ?thesis
    unfolding set_message'_def seL4_SetMR'_def puts_def seL4_MessageInfo_new'_def
    by (auto simp: runs_to_iff moved_def words_def reply_words_def info_word_def fupdate_def)
qed

section \<open>The tool\<close>

lemma anything_moves:
  assumes "t \<in> does_anything a s" "good s" shows "moved [a] [] s t"
  using assms unfolding does_anything_def moved_def good_def table_def by (auto simp: hrs_mem_update)

lemma signal_c [runs_to_vcg]:
  assumes "good s"
  shows "any_wake' \<bullet> s \<lbrace>\<lambda>Res _ t. moved [Signal 0] [] s t\<rbrace>" "any_tick' \<bullet> s \<lbrace>\<lambda>Res _ t. moved [Signal 1] [] s t\<rbrace>"
  unfolding any_wake'_def any_tick'_def any_signal'_def using anything_moves[OF _ assms] by (auto simp: runs_to_iff)

lemma dispatch_moves:
  assumes good: "good s"
  shows "agentic_tool_dispatch' tool badge op arg number \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>A. moved A [] s t
     \<and> (agentic_tool_reply_C.status_C r = 4 \<longrightarrow> badge \<noteq> 0 \<and> badge < 256)\<rbrace>"
proof -
  have g: "table s tool" "has_handler s tool" "ptr_span tool \<inter> ptr_span sessions_' = {}" "ptr_span tool \<subseteq> fixed (outside s)"
    using good unfolding good_def table_def by blast+
  have carried: "moved [Handle badge arg &(place badge\<rightarrow>[''last_C''])] [] s t" if "carried_out badge arg number r s t" "badge < 256" for r t
  proof -
    have "mem t a = mem s a" if "a \<in> ptr_span tool" for a
    proof -
      have "a \<in> fixed (outside s) - ptr_span (place badge)" using that g(3,4) place_in[OF \<open>badge < 256\<close>] by blast
      then show ?thesis using \<open>carried_out badge arg number r s t\<close> unfolding carried_out_def by blast
    qed
    then show ?thesis using that(1) unfolding carried_out_def moved_def by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF request_answered[OF g(1-3)]]) (auto simp: not_le split: if_splits intro: moved_refl carried)
qed

lemma clean_up_moves:
  assumes good: "good s"
  shows "agentic_tool_clean_up' tool steps badge \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>A. moved A [] s t\<rbrace>"
proof -
  have g: "c_guard tool" "c_guard sessions_'" "ptr_span tool \<inter> ptr_span sessions_' = {}"
    using good unfolding good_def table_def by blast+
  define only where "only u \<longleftrightarrow> (\<exists>A. moved A [] s u)" for u
  have [simp]: "only s" unfolding only_def using moved_refl by blast
  have asks: "any_drain' badge \<bullet> u \<lbrace>\<lambda>Res r t. only t\<rbrace>" "any_abort' badge \<bullet> u \<lbrace>\<lambda>Res r t. only t\<rbrace>" if o: "only u" for u
  proof -
    obtain A where m: "moved A [] s u" using o unfolding only_def by blast
    have "only t" if "t \<in> does_anything a u" for a t
      using moved_trans[OF m anything_moves[OF that moved_good[OF m good]]] unfolding only_def by auto
    then show "any_drain' badge \<bullet> u \<lbrace>\<lambda>Res r t. only t\<rbrace>" "any_abort' badge \<bullet> u \<lbrace>\<lambda>Res r t. only t\<rbrace>"
      unfolding any_drain'_def any_abort'_def by (auto simp: runs_to_iff)
  qed
  have writes: "only (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update sessions_' (F a)) a) t)" if "only t" for t F
  proof -
    have "heap_update sessions_' v m a = m a" if "a \<in> ptr_span tool" for v m a by (rule other_byte) (use that g(3) in blast)
    then show ?thesis using that unfolding only_def moved_def by (simp add: hrs_mem_update)
  qed
  have writes2: "only (t_hrs_'_update ((\<lambda>a. hrs_mem_update (heap_update sessions_' (F a)) a) \<circ> (\<lambda>a. hrs_mem_update (heap_update sessions_' (G a)) a)) t)"
    if "only t" for t F G using writes[OF writes[OF that, of G], of F] by (simp add: comp_def)
  have fields: "drain_C (h_val (mem u) tool) = NULL \<or> drain_C (h_val (mem u) tool) = any_tool.any_drain"
      "abort_C (h_val (mem u) tool) = NULL \<or> abort_C (h_val (mem u) tool) = any_tool.any_abort"
    if "only u" for u using that moved_good[OF _ good] unfolding only_def good_def table_def by blast+
  note asks[runs_to_vcg]
  have "agentic_tool_clean_up' tool steps badge \<bullet> s \<lbrace>\<lambda>Res r t. only t\<rbrace>"
    unfolding ts.agentic_tool_clean_up'_def
    apply runs_to_vcg
    apply (simp_all add: g writes)
    using fields[of s]
    apply simp_all
    apply (auto simp: writes2 dest: fields)
    done
  then show ?thesis unfolding only_def .
qed

section \<open>Local variables\<close>

lemma borrowed:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> (unit, unit, globals) spec_monad"
  assumes s: "good s"
    and f: "\<And>p u. c_guard p \<Longrightarrow> ptr_span p \<subseteq> unused s \<Longrightarrow> unused u = unused s - ptr_span p \<Longrightarrow> good u \<Longrightarrow> outside u = outside s
      \<Longrightarrow> (\<forall>b. session u b = session s b) \<Longrightarrow> f p \<bullet> u \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C u t \<and> R A C\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C s t \<and> R A C\<rbrace>"
  unfolding globals.with_fresh_stack_ptr_def on_exit_def
  apply runs_to_vcg
  subgoal premises p for v d vs bs
  proof -
    have guard: "c_guard v" using p(1) by (rule stack_allocs_cases) simp
    have free: "ptr_span v \<subseteq> unused s" "stack_free d = unused s - ptr_span v"
      using stack_allocs_stack_subset_stack_free[OF p(1)] stack_free_stack_allocs[OF p(1)] by simp_all
    have apart: "ptr_span v \<inter> own_data = {}" using free(1) s unfolding good_def by blast
    have other: "heap_update_list (ptr_val v) bs m x = m x" if "x \<in> own_data" "length bs = size_of TYPE('a)" for bs m x
      using that apart by (subst heap_update_nmem_same) auto
    let ?u = "\<lambda>w. t_hrs_'_update (hrs_mem_update (heap_update_padding v w (take (size_of TYPE('a)) bs)) \<circ> hrs_htd_update (\<lambda>_. d)) s"
    have um: "mem (?u w) x = mem s x" if "x \<in> own_data" for w x
      using that p(4) unfolding heap_update_padding_def by (simp add: hrs_mem_update other)
    have uu: "unused (?u w) = unused s - ptr_span v" "outside (?u w) = outside s" for w using free(2) by (simp_all add: hrs_htd_update)
    have tool_same: "h_val (mem (?u w)) tool = h_val (mem s) tool" for w by (rule h_val_same) (use um in \<open>auto simp: own_data_def\<close>)
    have good: "good (?u w)" for w
      using s unfolding good_def table_def has_handler_def tool_same uu by blast
    have sess: "session (?u w) b = session s b" for w b by (rule sessions_same) (use um in \<open>auto simp: own_data_def\<close>)
    have end': "moved A C s (t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val v) bs) \<circ> hrs_htd_update (stack_releases (Suc 0) v)) t)"
      if "moved A C (?u w) t" "length bs = size_of TYPE('a)" for t bs A C w
      using that um uu free(1) stack_free_stack_releases[of "Suc 0" v] guard[unfolded c_guard_def]
      unfolding moved_def by (auto simp: hrs_mem_update hrs_htd_update other own_data_def)
    have leave: "\<exists>A C. moved A C s (t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val v) bs) \<circ> hrs_htd_update (stack_releases (Suc 0) v)) t) \<and> R A C"
      if "moved A C (?u w) t" "R A C" "length bs = size_of TYPE('a)" for t bs A C w
      using end'[OF that(1,3)] that(2) by blast
    show ?thesis
      by (rule runs_to_weaken[OF f[OF guard free(1) uu(1) good uu(2)]])
        (use sess in \<open>auto simp: runs_to_iff split: exception_or_result_splits intro!: Ex_list_of_length leave\<close>)
  qed
  done

section \<open>The turn of a client\<close>

text \<open>An answer goes only to a client whose call was due an answer.\<close>

definition due :: "globals \<Rightarrow> 64 word set" where "due s = {b. b < 256 \<and> state_C (session s b) = DUE}"

definition an_answer :: "globals \<Rightarrow> 64 word \<Rightarrow> server_call \<Rightarrow> bool" where
  "an_answer s replies c \<longleftrightarrow> (\<exists>b \<in> due s. c = Sends (replies + b) 4 (reply_words (last_C (session s b))))"

definition takes_next :: "globals \<Rightarrow> 64 word ptr \<Rightarrow> agentic_tool_reply_C ptr \<Rightarrow> 8 word \<Rightarrow> globals \<Rightarrow> bool" where
  "takes_next s out reply r t \<longleftrightarrow> (if r = 0 then t = s else moved [] [] s t \<and>
    (\<exists>b \<in> due s. h_val (mem t) out = b \<and> h_val (mem t) reply = last_C (session s b) \<and> state_C (session t b) = ANSWERED \<and>
      (\<forall>b' < 256. b' \<noteq> b \<longrightarrow> session t b' = session s b')))"

lemma next_answer_c [runs_to_vcg]:
  assumes good: "good s" and guards: "c_guard out" "c_guard reply" and apart: "ptr_span out \<inter> own_data = {}" "ptr_span reply \<inter> own_data = {}"
    "ptr_span out \<inter> ptr_span reply = {}"
  shows "agentic_tool_next_answer' out reply \<bullet> s \<lbrace>\<lambda>Res r t. takes_next s out reply r t\<rbrace>"
proof -
  have g: "c_guard sessions_'" "ptr_span tool \<inter> ptr_span sessions_' = {}" using good unfolding good_def table_def by blast+
  have a: "ptr_span out \<inter> ptr_span sessions_' = {}" "ptr_span reply \<inter> ptr_span sessions_' = {}"
    and tool: "a \<in> ptr_span tool \<Longrightarrow> a \<notin> ptr_span sessions_' \<union> ptr_span out \<union> ptr_span reply" for a
    using apart(1,2) g(2) unfolding own_data_def by blast+
  have moves: "moved [] [] s t" if "\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and>
        (\<forall>x. x \<notin> ptr_span sessions_' \<union> ptr_span out \<union> ptr_span reply \<longrightarrow> m x = mem s x)" for t
    using that tool moved_mem by blast
  show ?thesis
    by (rule runs_to_weaken[OF shared_next_answer[OF g(1) guards a apart(3)]]) (use moves in \<open>auto simp: due_def takes_next_def split: if_splits\<close>)
qed

lemma finite_due [simp]: "finite (due s)" by simp

lemma send_loop:
  assumes good: "good s" and guards: "c_guard client" "c_guard reply"
    and apart: "ptr_span client \<inter> own_data = {}" "ptr_span reply \<inter> own_data = {}" "ptr_span client \<inter> ptr_span reply = {}"
  shows "do {
      more \<leftarrow> agentic_tool_next_answer' client reply;
      more \<leftarrow> whileLoop (\<lambda>more s. more \<noteq> 0)
        (\<lambda>more. do {
           r \<leftarrow> gets (\<lambda>s. h_val (hrs_mem (t_hrs_' s)) reply);
           i \<leftarrow> set_message' r;
           dest \<leftarrow> gets (\<lambda>s. replies + h_val (hrs_mem (t_hrs_' s)) client);
           ret \<leftarrow> seL4_Send' dest i;
           agentic_tool_next_answer' client reply
         }) more;
      skip
    } \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C s t \<and> A = [] \<and> (\<forall>c \<in> set C. an_answer s replies c)\<rbrace>"
proof -
  let ?I = "\<lambda>more t. \<exists>C. moved [] C s t \<and> (\<forall>c \<in> set C. an_answer s replies c)
      \<and> (\<forall>b < 256. session t b = session s b \<or> state_C (session t b) = ANSWERED)
      \<and> (more \<noteq> 0 \<longrightarrow> (\<exists>b \<in> due s. h_val (mem t) client = b \<and> h_val (mem t) reply = last_C (session s b)))"
  let ?R = "measure (\<lambda>(more :: 8 word, t). if more = 0 then 0 else Suc (card (due t)))"
  let ?J = "\<lambda>t more u. ?I more u \<and> (more \<noteq> 0 \<longrightarrow> card (due u) < card (due t))"
  have next': "agentic_tool_next_answer' client reply \<bullet> t \<lbrace>\<lambda>Res more u. ?J t more u\<rbrace>"
    if t: "moved [] C s t" "\<forall>c \<in> set C. an_answer s replies c" "\<forall>b < 256. session t b = session s b \<or> state_C (session t b) = ANSWERED" for C t
  proof -
    have key: "?J t more u" if "takes_next t client reply more u" for more u
    proof (cases "more = 0")
      case True
      then show ?thesis using that t unfolding takes_next_def by auto
    next
      case False
      let ?b = "h_val (mem u) client"
      have m: "moved [] [] t u" and b: "?b \<in> due t"
        and u: "h_val (mem u) reply = last_C (session t ?b)" "state_C (session u ?b) = ANSWERED"
          "\<forall>b' < 256. b' \<noteq> ?b \<longrightarrow> session u b' = session t b'" using that False unfolding takes_next_def by auto
      have old: "session t ?b = session s ?b" "?b \<in> due s" using b t(3) by (auto simp: due_def DUE_def ANSWERED_def)
      have "due u = due t - {?b}" using u(2,3) by (auto simp: due_def DUE_def ANSWERED_def)
      then have "card (due u) < card (due t)" using b by (metis card_Diff1_less finite_due)
      moreover have "moved [] C s u" using moved_trans[OF t(1) m] by simp
      moreover have "\<forall>b < 256. session u b = session s b \<or> state_C (session u b) = ANSWERED" using u(2,3) t(3) by metis
      ultimately show ?thesis using t(2) u(1) old by auto
    qed
    show ?thesis
      by (rule runs_to_weaken[OF next_answer_c[OF moved_good[OF t(1) good] guards apart]]) (auto dest!: key)
  qed
  have turn: "do {
       r \<leftarrow> gets (\<lambda>s. h_val (hrs_mem (t_hrs_' s)) reply);
       i \<leftarrow> set_message' r;
       dest \<leftarrow> gets (\<lambda>s. replies + h_val (hrs_mem (t_hrs_' s)) client);
       ret \<leftarrow> seL4_Send' dest i;
       agentic_tool_next_answer' client reply
     } \<bullet> t \<lbrace>\<lambda>Res more' u. ?J t more' u\<rbrace>" if t: "?I more t" "more \<noteq> 0" for more t
  proof -
    obtain C where C: "moved [] C s t" "\<forall>c \<in> set C. an_answer s replies c" "\<forall>b < 256. session t b = session s b \<or> state_C (session t b) = ANSWERED"
      and b: "h_val (mem t) client \<in> due s" "h_val (mem t) reply = last_C (session s (h_val (mem t) client))" using t by blast
    let ?c = "Sends (replies + h_val (mem t) client) 4 (reply_words (h_val (mem t) reply))"
    have next2: "agentic_tool_next_answer' client reply \<bullet> v \<lbrace>\<lambda>Res more' u. ?J t more' u\<rbrace>"
      if u: "moved [] [] t u" "mem u = mem t" and v: "asks_kernel ?c u v" for u v
    proof -
      have "\<forall>b. session v b = session t b" using u(2) v unfolding asks_kernel_def by (simp add: session_def)
      moreover from this have "due v = due t" by (simp add: due_def)
      moreover have "moved [] (C @ [?c]) s v"
        using moved_trans[OF moved_trans[OF C(1) u(1)], of "[]" "[?c]" v] v unfolding asks_kernel_def by simp
      moreover have "an_answer s replies ?c" using b unfolding an_answer_def by auto
      ultimately show ?thesis using C(2,3) next'[of "C @ [?c]" v] by simp
    qed
    have g: "good u" if "moved [] [] t u" for u using moved_good[OF that moved_good[OF C(1) good]] .
    show ?thesis
      supply next_answer_c[runs_to_vcg del]
      apply runs_to_vcg
      apply (rule g, assumption)
      apply (rule runs_to_weaken[OF next2])
      apply auto
      done
  qed
  note next_answer_c[runs_to_vcg del]
  show ?thesis
    apply (rule runs_to_bind_res)
    apply (rule runs_to_weaken[OF next'[OF moved_refl]])
      apply simp_all
    apply (rule runs_to_bind_res)
    apply (rule runs_to_whileLoop_res[where I="?I" and R="?R"])
    subgoal for t0 more t by (rule runs_to_weaken[OF turn]) auto
    apply auto
    done
qed

theorem answers_sent [runs_to_vcg]:
  assumes good: "good s"
  shows "send_answers' replies \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C s t \<and> A = [] \<and> (\<forall>c \<in> set C. an_answer s replies c)\<rbrace>"
  unfolding ts.send_answers'_def
proof (rule borrowed[OF good], rule borrowed)
  fix p :: "64 word ptr" and u and q :: "agentic_tool_reply_C ptr" and v
  assume p: "c_guard p" "ptr_span p \<subseteq> unused s" "unused u = unused s - ptr_span p" "good u" "outside u = outside s" "\<forall>b. session u b = session s b"
    and q: "c_guard q" "ptr_span q \<subseteq> unused u" "unused v = unused u - ptr_span q" "good v" "outside v = outside u" "\<forall>b. session v b = session u b"
  have a: "ptr_span p \<inter> own_data = {}" "ptr_span q \<inter> own_data = {}" "ptr_span p \<inter> ptr_span q = {}"
    using p(2,3) q(2) good p(4) unfolding good_def by blast+
  have an: "an_answer v = an_answer s" using p(6) q(6) by (simp add: an_answer_def due_def fun_eq_iff)
  note loop = send_loop[OF q(4) p(1) q(1) a, of replies, unfolded an]
  show "do {
      guard (\<lambda>s. c_guard p);
      guard (\<lambda>_. c_guard q);
      more \<leftarrow> agentic_tool_next_answer' p q;
      more \<leftarrow> whileLoop (\<lambda>more s. more \<noteq> 0)
        (\<lambda>more. do {
           r \<leftarrow> gets (\<lambda>s. h_val (hrs_mem (t_hrs_' s)) q);
           i \<leftarrow> set_message' r;
           dest \<leftarrow> gets (\<lambda>s. replies + h_val (hrs_mem (t_hrs_' s)) p);
           ret \<leftarrow> seL4_Send' dest i;
           agentic_tool_next_answer' p q
         }) more;
      skip
    } \<bullet> v \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C v t \<and> A = [] \<and> (\<forall>c \<in> set C. an_answer s replies c)\<rbrace>"
    using loop p(1) q(1) by (simp add: runs_to_guard_bind_iff)
qed (use good in blast)+

lemma answers_listed: "an_answer s replies c \<Longrightarrow> server_may endpoint replies c"
  unfolding an_answer_def due_def reply_words_def by auto

section \<open>What the monitor asks\<close>

text \<open>
  \<open>box\<close> is the mailbox, a page that the monitor shares with this server. The proof takes it that the monitor does not write to it at the
  same moment. The server says yes only if all that was asked is done. For an abort, that includes that the capability to
  answer the client, which it may have saved, is gone from its slot.
\<close>

definition mailbox_apart :: "agentic_tool_mailbox_C ptr \<Rightarrow> bool" where
  "mailbox_apart box \<longleftrightarrow> c_guard box \<and> ptr_span box \<inter> own_data = {}"

text \<open>\<open>fine e replies s t\<close>: between \<open>s\<close> and \<open>t\<close> the server made only calls that it may make.\<close>

definition fine :: "64 word \<Rightarrow> 64 word \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "fine endpoint replies s t \<longleftrightarrow> (\<exists>A C. moved A C s t \<and> (\<forall>c \<in> set C. server_may endpoint replies c))"

lemma fine_refl [simp]: "fine e replies s s" unfolding fine_def using moved_refl by fastforce

lemma fine_good: "fine e replies s t \<Longrightarrow> good s \<Longrightarrow> good t" unfolding fine_def using moved_good by blast

lemma fine_then:
  assumes "fine e replies s t" "moved A C t u" "\<And>c. c \<in> set C \<Longrightarrow> server_may e replies c"
  shows "fine e replies s u"
proof -
  obtain A' C' where a: "moved A' C' s t" "\<forall>c \<in> set C'. server_may e replies c" using assms(1) unfolding fine_def by blast
  have "moved (A' @ A) (C' @ C) s u" by (rule moved_trans[OF a(1) assms(2)])
  then show ?thesis unfolding fine_def using a(2) assms(3) by (intro exI[of _ "A' @ A"] exI[of _ "C' @ C"]) auto
qed

lemma fine_trans: "fine e replies s t \<Longrightarrow> fine e replies t u \<Longrightarrow> fine e replies s u"
  using fine_then unfolding fine_def[of _ _ t] by blast

lemma clean_up_told:
  assumes good: "good s"
  shows "agentic_tool_clean_up' tool steps badge \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>A. moved A [] s t \<and> (r \<noteq> 0 \<longrightarrow> badge \<noteq> 0 \<and> badge < 256
    \<and> (drains steps \<or> aborts steps) \<and> (drains steps \<longrightarrow> Drain badge True \<in> set A)
    \<and> (aborts steps \<longrightarrow> Abort badge True \<in> set A \<and> state_C (session t badge) = ANSWERED))\<rbrace>"
proof -
  have table: "table s tool" using good unfolding good_def by blast
  let ?told = "\<lambda>r t. \<exists>A. moved A [] s t \<and> (r \<noteq> 0 \<longrightarrow> badge \<noteq> 0 \<and> badge < 256
    \<and> (drains steps \<or> aborts steps) \<and> (drains steps \<longrightarrow> Drain badge True \<in> set A)
    \<and> (aborts steps \<longrightarrow> Abort badge True \<in> set A \<and> state_C (session t badge) = ANSWERED))"
  have key: "?told r t" if m: "\<exists>A. moved A [] s t" and c: "if badge = 0 \<or> 256 \<le> badge \<or> \<not> drains steps \<and> \<not> aborts steps then r = 0 \<and> t = s
    else \<exists>d a. cleaned tool steps badge s d a (r \<noteq> 0) t" for r :: "8 word" and t
  proof (cases "r = 0")
    case True then show ?thesis using m by simp
  next
    case False
    then obtain d a where "cleaned tool steps badge s d a True t" and b: "badge \<noteq> 0" "badge < 256" "drains steps \<or> aborts steps"
      using c by (auto simp: not_le split: if_splits)
    then have d: "drains steps \<Longrightarrow> drain_C (h_val (mem s) tool) \<noteq> NULL \<and> d" "aborts steps \<Longrightarrow> abort_C (h_val (mem s) tool) \<noteq> NULL \<and> a"
      and st: "aborts steps \<Longrightarrow> state_C (session t badge) = ANSWERED"
      and ask: "asked (outside t) = asked (outside s) @ (if drains steps then [Drain badge True] else []) @ (if aborts steps then [Abort badge True] else [])"
      unfolding cleaned_def Let_def by auto
    obtain A where A: "moved A [] s t" using m by blast
    then have "A = (if drains steps then [Drain badge True] else []) @ (if aborts steps then [Abort badge True] else [])"
      using ask unfolding moved_def by simp
    then show ?thesis using A b st by (intro exI[of _ A]) auto
  qed
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI, OF clean_up_moves[OF good] clean_up[OF table]]]) (clarsimp, rule key, blast, assumption)
qed

lemma box_kept:
  assumes "mailbox_apart box"
  shows "moved [] [] t (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (F a)) a) t)"
    "session (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (F a)) a) t) b = session t b"
proof -
  have o: "heap_update box v m a = m a" if "a \<in> own_data" for v m a by (rule other_byte) (use that assms in \<open>auto simp: mailbox_apart_def\<close>)
  show "moved [] [] t (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (F a)) a) t)"
    unfolding moved_def using o by (simp add: hrs_mem_update own_data_def)
  show "session (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (F a)) a) t) b = session t b"
    by (rule sessions_same) (use o in \<open>simp add: hrs_mem_update own_data_def\<close>)
qed

theorem monitor_answered:
  assumes good: "good s" and box: "mailbox_apart box"
  defines "b \<equiv> h_val (mem s) box"
  shows "answer_monitor' box replies \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>A C. moved A C s t
    \<and> (\<forall>c \<in> set C. \<exists>ok. c = Deletes replies (badge_C b) 8 ok \<and> badge_C b \<noteq> 0 \<and> badge_C b < 256)
    \<and> answered_C (h_val (mem t) box) = agentic_tool_mailbox_C.number_C b
    \<and> (ok_C (h_val (mem t) box) \<noteq> 0 \<longrightarrow> badge_C b \<noteq> 0 \<and> badge_C b < 256 \<and> (drains (steps_C b) \<or> aborts (steps_C b))
      \<and> (drains (steps_C b) \<longrightarrow> Drain (badge_C b) True \<in> set A)
      \<and> (aborts (steps_C b) \<longrightarrow> Abort (badge_C b) True \<in> set A \<and> C = [Deletes replies (badge_C b) 8 True]
        \<and> state_C (session t (badge_C b)) = ANSWERED))\<rbrace>"
proof -
  have g: "c_guard box" "c_guard tool" using good box unfolding good_def table_def mailbox_apart_def by blast+
  let ?P = "\<lambda>t A C ok. moved A C s t \<and> (\<forall>c \<in> set C. \<exists>ok. c = Deletes replies (badge_C b) 8 ok \<and> badge_C b \<noteq> 0 \<and> badge_C b < 256)
    \<and> (ok \<noteq> (0 :: 8 word) \<longrightarrow> badge_C b \<noteq> 0 \<and> badge_C b < 256 \<and> (drains (steps_C b) \<or> aborts (steps_C b))
      \<and> (drains (steps_C b) \<longrightarrow> Drain (badge_C b) True \<in> set A)
      \<and> (aborts (steps_C b) \<longrightarrow> Abort (badge_C b) True \<in> set A \<and> C = [Deletes replies (badge_C b) 8 True]
        \<and> state_C (session t (badge_C b)) = ANSWERED))"
  have finish: "do {
      modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (ok_C_update (\<lambda>a. UCAST(8 \<rightarrow> 64) ok) (h_val (hrs_mem a) box))) a));
      modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update box (answered_C_update (\<lambda>a. agentic_tool_mailbox_C.number_C b) (h_val (hrs_mem a) box))) a))
    } \<bullet> t \<lbrace>\<lambda>Res _ t. \<exists>A C. ?P t A C ok \<and> answered_C (h_val (mem t) box) = agentic_tool_mailbox_C.number_C b
      \<and> (ok_C (h_val (mem t) box) \<noteq> 0 \<longleftrightarrow> ok \<noteq> 0)\<rbrace>" if some: "\<exists>A C. ?P t A C ok" for t ok
  proof -
    obtain A C where p: "?P t A C ok" using some by blast
    let ?first = "\<lambda>a. hrs_mem_update (heap_update box (ok_C_update (\<lambda>a. UCAST(8 \<rightarrow> 64) ok) (h_val (hrs_mem a) box))) a"
      and ?second = "\<lambda>a. hrs_mem_update (heap_update box (answered_C_update (\<lambda>a. agentic_tool_mailbox_C.number_C b) (h_val (hrs_mem a) box))) a"
    let ?u = "t_hrs_'_update ?second (t_hrs_'_update ?first t)"
    have "?P ?u A C ok"
      using p box_kept[OF box, where t=t] box_kept[OF box, where t="t_hrs_'_update ?first t"] moved_trans[of A C s t "[]" "[]"]
        moved_trans[of A C s "t_hrs_'_update ?first t" "[]" "[]"] by (simp only: append_Nil2) blast
    moreover have "h_val (mem ?u) box = answered_C_update (\<lambda>a. agentic_tool_mailbox_C.number_C b) (ok_C_update (\<lambda>a. UCAST(8 \<rightarrow> 64) ok) (h_val (mem t) box))"
      by (simp add: hrs_mem_update h_val_heap_update)
    moreover have "UCAST(8 \<rightarrow> 64) ok = 0 \<longleftrightarrow> ok = 0" by (rule ucast_is_0)
    ultimately have "\<exists>A C. ?P ?u A C ok \<and> answered_C (h_val (mem ?u) box) = agentic_tool_mailbox_C.number_C b \<and> (ok_C (h_val (mem ?u) box) \<noteq> 0 \<longleftrightarrow> ok \<noteq> 0)"
      by auto
    then show ?thesis by - (rule runs_to_bind_res, simp add: runs_to_iff)
  qed
  have reads: "whileLoop (\<lambda>(badge, number, steps) s. number \<noteq> agentic_tool_mailbox_C.number_C (h_val (hrs_mem (t_hrs_' s)) box)) B
      (x, agentic_tool_mailbox_C.number_C b, z) \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (x, agentic_tool_mailbox_C.number_C b, z)\<rbrace>" for x z B
    by (subst whileLoop_unroll) (simp add: b_def runs_to_iff)
  have decide: "condition (\<lambda>_. ok \<noteq> 0 \<and> steps_C b AND SCAST(32 signed \<rightarrow> 64) AGENTIC_TOOL_ABORT \<noteq> 0)
      (do { r \<leftarrow> seL4_CNode_Delete' replies (badge_C b) 8; return (if r = sint seL4_NoError then 1 else 0) }) (return ok) \<bullet> t
      \<lbrace>\<lambda>Res ok' u. \<exists>A C. ?P u A C ok'\<rbrace>"
    if m: "moved A [] s t" and yes: "ok \<noteq> 0 \<longrightarrow> badge_C b \<noteq> 0 \<and> badge_C b < 256
      \<and> (drains (steps_C b) \<or> aborts (steps_C b)) \<and> (drains (steps_C b) \<longrightarrow> Drain (badge_C b) True \<in> set A)
      \<and> (aborts (steps_C b) \<longrightarrow> Abort (badge_C b) True \<in> set A \<and> state_C (session t (badge_C b)) = ANSWERED)" for A ok t
  proof (cases "ok \<noteq> 0 \<and> aborts (steps_C b)")
    case False
    have "\<not> (ok \<noteq> 0 \<and> steps_C b AND SCAST(32 signed \<rightarrow> 64) AGENTIC_TOOL_ABORT \<noteq> 0)"
      using False yes steps_known(3)[of "steps_C b"] by (auto simp: AGENTIC_TOOL_ABORT_def)
    moreover have "\<exists>A C. ?P t A C ok" by (rule exI[of _ A], rule exI[of _ "[]"]) (use m yes False in auto)
    ultimately show ?thesis by (simp only: runs_to_condition_iff if_False runs_to_yield_iff exception_or_result_cases case_exception_or_result_Result)
  next
    case True
    have c: "ok \<noteq> 0 \<and> steps_C b AND SCAST(32 signed \<rightarrow> 64) AGENTIC_TOOL_ABORT \<noteq> 0"
      using True yes steps_known(3)[of "steps_C b"] by (auto simp: AGENTIC_TOOL_ABORT_def)
    have "?P u A [Deletes replies (badge_C b) 8 (r = 0)] (if r = 0 then 1 else 0)" if a: "asks_kernel (Deletes replies (badge_C b) 8 (r = 0)) t u" for r :: int and u
    proof -
      have mv: "moved A [Deletes replies (badge_C b) 8 (r = 0)] s u" and same: "session u (badge_C b) = session t (badge_C b)"
        using a moved_trans[OF m, of "[]" "[Deletes replies (badge_C b) 8 (r = 0)]" u] unfolding asks_kernel_def by simp_all
      have y: "badge_C b \<noteq> 0" "badge_C b < 256" "drains (steps_C b) \<longrightarrow> Drain (badge_C b) True \<in> set A"
          "Abort (badge_C b) True \<in> set A" "state_C (session t (badge_C b)) = ANSWERED" using True yes by blast+
      show ?thesis using mv y True by (cases "r = 0") (simp_all add: same)
    qed
    note one = this
    define K where "K v u \<longleftrightarrow> (\<exists>A C. ?P u A C v)" for v u
    have key: "K (if r = 0 then 1 else 0) u" if "asks_kernel (Deletes replies (badge_C b) 8 (r = 0)) t u" for r :: int and u
      unfolding K_def by (rule exI, rule exI) (rule one[OF that])
    have "do { r \<leftarrow> seL4_CNode_Delete' replies (badge_C b) 8; return (if r = sint seL4_NoError then 1 else 0) } \<bullet> t \<lbrace>\<lambda>Res v u. K v u\<rbrace>"
      by (rule runs_to_bind_res, rule runs_to_weaken[OF kernel_c(4)[OF moved_good[OF m good]]]) (auto simp: seL4_NoError_def runs_to_iff dest: key)
    then show ?thesis using c by (simp only: K_def runs_to_condition_iff simp_thms if_True)
  qed
  note reads' = reads[unfolded b_def] and told' = clean_up_told[OF good, of "steps_C b" "badge_C b", unfolded b_def]
  show ?thesis
    unfolding ts.answer_monitor'_def
    supply clean_up_told[runs_to_vcg del]
    apply runs_to_vcg
    using g
    apply simp_all
    apply (rule runs_to_weaken[OF reads'])
    apply clarsimp
    apply (rule runs_to_bind_res)
    apply (rule runs_to_weaken[OF told'])
    apply clarsimp
    apply (rule runs_to_bind_res)
    apply (rule runs_to_weaken[OF decide[unfolded b_def]])
      apply assumption
     apply assumption
    apply clarsimp
    apply (rule runs_to_weaken[OF finish[unfolded b_def]])
     apply blast
    apply (auto simp: b_def)
    done
qed

theorem signals_taken:
  assumes good: "good s" and box: "badge AND 0x100 \<noteq> 0 \<Longrightarrow> mailbox_apart box"
  shows "take_signals' badge box replies \<bullet> s \<lbrace>\<lambda>Res _ t. fine endpoint replies s t\<rbrace>"
proof -
  let ?fine = "fine endpoint replies s"
  have monitor: "answer_monitor' box replies \<bullet> u \<lbrace>\<lambda>Res _ t. ?fine t\<rbrace>" if "?fine u" "mailbox_apart box" for u
    by (rule runs_to_weaken[OF monitor_answered[OF fine_good[OF that(1) good] that(2)]])
      (clarsimp, rule fine_then[OF that(1)], assumption, drule(1) bspec, auto simp: word_neq_0_conv)
  have signals: "any_wake' \<bullet> u \<lbrace>\<lambda>Res _ t. ?fine t\<rbrace>" "any_tick' \<bullet> u \<lbrace>\<lambda>Res _ t. ?fine t\<rbrace>" if "?fine u" for u
    by (rule runs_to_weaken[OF signal_c(1)[OF fine_good[OF that good]]], auto intro: fine_then[OF that])
      (rule runs_to_weaken[OF signal_c(2)[OF fine_good[OF that good]]], auto intro: fine_then[OF that])
  have sends: "send_answers' replies \<bullet> u \<lbrace>\<lambda>Res _ t. ?fine t\<rbrace>" if "?fine u" for u
    by (rule runs_to_weaken[OF answers_sent[OF fine_good[OF that good]]]) (auto intro!: fine_then[OF that] answers_listed)
  have tool: "c_guard tool" "wake_C (h_val (mem u) tool) = NULL \<or> wake_C (h_val (mem u) tool) = any_tool.any_wake"
      "tick_C (h_val (mem u) tool) = NULL \<or> tick_C (h_val (mem u) tool) = any_tool.any_tick" if "?fine u" for u
    using fine_good[OF that good] unfolding good_def table_def by blast+
  note signal_c[runs_to_vcg del] answers_sent[runs_to_vcg del] monitor[runs_to_vcg] signals[runs_to_vcg] sends[runs_to_vcg]
  show ?thesis
    unfolding ts.take_signals'_def
    apply runs_to_vcg
    using box tool[OF fine_refl]
    apply (simp_all add: tool)
    apply (auto dest: tool)
    done
qed

section \<open>One turn, and any number of them\<close>

lemma client_served:
  assumes good: "good s"
  shows "serve_client' info badge replies \<bullet> s \<lbrace>\<lambda>Res r t. fine endpoint replies s t
    \<and> (agentic_tool_reply_C.status_C r = 4 \<longrightarrow> badge \<noteq> 0 \<and> badge < 256)\<rbrace>"
proof -
  have sends: "send_answers' replies \<bullet> u \<lbrace>\<lambda>Res _ t. fine endpoint replies s t\<rbrace>" if "moved A [] s u" for u A
  proof -
    have f: "fine endpoint replies s u" using that unfolding fine_def by fastforce
    show ?thesis
      by (rule runs_to_weaken[OF answers_sent[OF fine_good[OF f good]]]) (auto intro!: fine_then[OF f] answers_listed)
  qed
  have guard: "c_guard tool" using good unfolding good_def table_def by blast
  note answers_sent[runs_to_vcg del] dispatch_moves[OF good, runs_to_vcg]
  show ?thesis
    unfolding ts.serve_client'_def seL4_MessageInfo_get_length'_def seL4_MessageInfo_get_label'_def
    apply runs_to_vcg
    apply (auto simp: guard intro!: runs_to_weaken[OF sends])
    done
qed

lemma caller_held:
  assumes good: "good s" and badge: "badge \<noteq> 0" "badge < 256"
  shows "hold_caller' replies badge \<bullet> s \<lbrace>\<lambda>Res _ t. fine endpoint replies s t\<rbrace>"
proof -
  have step: "fine endpoint replies s t" if "asks_kernel c u t" "fine endpoint replies s u" "server_may endpoint replies c" for c u t
    using that fine_then[of endpoint replies s u "[]" "[c]" t] unfolding asks_kernel_def by simp
  show ?thesis
    unfolding ts.hold_caller'_def
    apply runs_to_vcg
    using good badge
    apply (auto intro: step[OF _ step[OF _ fine_refl]] step[OF _ fine_refl] asks_good simp: word_neq_0_conv)
    done
qed

theorem turn_served:
  assumes good: "good s" and guard: "c_guard badge_at" and box: "mailbox_apart box"
  shows "serve_one' endpoint replies box info badge_at \<bullet> s \<lbrace>\<lambda>Res _ t. good t \<and> fine endpoint replies s t\<rbrace>"
proof -
  let ?fine = "fine endpoint replies s"
  have step: "good t \<and> ?fine t" if "asks_kernel c u t" "?fine u" "server_may endpoint replies c" for c u t
    using that fine_then[of endpoint replies s u "[]" "[c]" t] fine_good[OF _ good] unfolding asks_kernel_def by auto
  have waits: "seL4_Recv' endpoint badge_at \<bullet> u \<lbrace>\<lambda>Res _ t. good t \<and> ?fine t\<rbrace>" if "?fine u" for u
    by (rule runs_to_weaken[OF kernel_c(1)[OF fine_good[OF that good]]]) (auto dest!: step[OF _ that])
  have replies: "set_message' r \<bullet> u \<lbrace>\<lambda>Res i v. seL4_ReplyRecv' endpoint i badge_at \<bullet> v \<lbrace>\<lambda>Res _ t. good t \<and> ?fine t\<rbrace>\<rbrace>"
    if u: "?fine u" and r: "agentic_tool_reply_C.status_C r \<noteq> 4" for u r
  proof -
    have s: "says (reply_words r)" using r unfolding says_def reply_words_def by (simp add: scast_eq_four)
    have send: "seL4_ReplyRecv' endpoint i badge_at \<bullet> v \<lbrace>\<lambda>Res _ t. good t \<and> ?fine t\<rbrace>"
      if v: "moved [] [] u v" "info_word i = 4" "words (message (outside v)) = reply_words r" for i v
    proof -
      have f: "?fine v" using fine_then[OF u v(1)] by simp
      show ?thesis
        by (rule runs_to_weaken[OF kernel_c(2)[OF fine_good[OF f good]]]) (use s in \<open>auto simp: v dest!: step[OF _ f]\<close>)
    qed
    show ?thesis
      by (rule runs_to_weaken[OF set_message_c]) (auto intro!: send)
  qed
  have holds: "hold_caller' replies badge \<bullet> u \<lbrace>\<lambda>Res _ t. ?fine t\<rbrace>" if "?fine u" "badge \<noteq> 0" "badge < 256" for u badge
    by (rule runs_to_weaken[OF caller_held[OF fine_good[OF that(1) good] that(2,3)]]) (auto intro: fine_trans[OF that(1)])
  note signals_taken[OF good box, runs_to_vcg] client_served[OF good, runs_to_vcg] waits[runs_to_vcg] holds[runs_to_vcg]
  note kernel_c[runs_to_vcg del] set_message_c[runs_to_vcg del]
  show ?thesis
    unfolding ts.serve_one'_def
    apply runs_to_vcg
    using guard
    apply (auto simp: AGENTIC_TOOL_HELD_def intro!: replies)
    done
qed

text \<open>
  \<open>main\<close> sets the server up, waits for a first message, and then serves one after the other in a loop that never ends. AutoCorres2 gives no
  result for such a loop, so \<open>turns\<close> follows it for any number of rounds.
\<close>

lemma main_is_a_loop:
  "main' argc argv = condition (\<lambda>_. argc < 3) (return 1) (do {
     endpoint \<leftarrow> argument' argc argv 0;
     replies \<leftarrow> argument' argc argv 1;
     box \<leftarrow> argument' argc argv 2;
     set_up_tool' argc argv;
     globals.with_fresh_stack_ptr 1 (\<lambda>_. UNIV) (\<lambda>badge_at. do {
       guard (\<lambda>_. c_guard badge_at);
       info \<leftarrow> seL4_Recv' endpoint badge_at;
       whileLoop (\<lambda>_ _. True) (\<lambda>info. serve_one' endpoint replies (PTR(agentic_tool_mailbox_C) box) info badge_at) info;
       skip
     });
     fail
   })"
  unfolding ts.main'_def by (simp add: ARG_REQUIRED_def ARG_ENDPOINT_def ARG_REPLIES_def ARG_MAILBOX_def)

inductive turns for endpoint replies box badge_at s where
  first: "reaches (seL4_Recv' endpoint badge_at) s (Result info) t \<Longrightarrow> turns endpoint replies box badge_at s 0 info t"
| again: "turns endpoint replies box badge_at s n info t \<Longrightarrow> reaches (serve_one' endpoint replies box info badge_at) t (Result info') u
    \<Longrightarrow> turns endpoint replies box badge_at s (Suc n) info' u"

theorem server_calls_listed:
  assumes "turns endpoint replies box badge_at s n info t" "good s" "c_guard badge_at" "mailbox_apart box"
  shows "good t \<and> fine endpoint replies s t"
  using assms(1)
proof induction
  case (first info t)
  from runs_toD2[OF kernel_c(1)[OF assms(2)] first] have a: "asks_kernel (Receives endpoint) s t" by auto
  then show ?case using asks_good[OF a assms(2)] fine_then[OF fine_refl, of "[]" "[Receives endpoint]" s t endpoint] unfolding asks_kernel_def by simp
next
  case (again n info t info' u)
  from runs_toD2[OF turn_served[OF _ assms(3,4)] again(2)] again(3) show ?case by (auto intro: fine_trans)
qed

theorem server_always_goes_on: "good s \<Longrightarrow> c_guard badge_at \<Longrightarrow> mailbox_apart box \<Longrightarrow> succeeds (serve_one' endpoint replies box info badge_at) s"
  using turn_served by (metis holds_top_post_state runs_to.rep_eq succeeds_def)

lemma set_up_moves:
  assumes good: "good s" and argv: "\<And>i. 0 \<le> i \<Longrightarrow> i < argc \<Longrightarrow> c_guard (argv +\<^sub>p i)"
  shows "set_up_tool' argc argv \<bullet> s \<lbrace>\<lambda>Res _ t. good t \<and> outside t = outside s\<rbrace>"
proof -
  have arg: "argument' argc argv i \<bullet> u \<lbrace>\<lambda>Res _ t. t = u\<rbrace>" if "0 \<le> i" for i u
    unfolding argument'_def strtoul'_def using argv[OF that] by (auto simp: runs_to_iff)
  note arg[runs_to_vcg]
  show ?thesis
    unfolding ts.set_up_tool'_def ts.set_link'_def agentic_tool_set_buffers'_def agentic_tool_set_sink'_def agentic_tool_set_private'_def
      agentic_tool_set_link'_def
    apply runs_to_vcg
    apply (simp_all add: ARG_BUFFERS_def ARG_BUFFER_COUNT_def ARG_SINK_def ARG_LINK_def ARG_NETWORK_def ARG_SECONDS_def ARG_ALLOWED_def ARG_PRIVATE_def)
    using good
    apply (auto simp: good_def table_def has_handler_def)
    done
qed

end
end

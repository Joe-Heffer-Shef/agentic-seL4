(*  Title:      Agentic_C_Dispatch.thy
    Reading a message: agentic_dispatch runs the operation that the message names, and refuses a
    malformed one without changing anything.
*)

theory Agentic_C_Dispatch
  imports Agentic_C_Failure
begin

section \<open>What a message asks for\<close>

text \<open>
  A message has an operation number and a list of 64-bit words. \<open>decode\<close> says which request
  it stands for, or that it is malformed. It is written from the list of operations in
  \<open>monitor.h\<close>, and not from the C code, so it is what a person has to check.

  Domains, objects, slots and rights are 32-bit numbers, so a larger word is refused and not cut short.
\<close>

definition args_at :: "lifted_globals \<Rightarrow> 64 word ptr \<Rightarrow> nat \<Rightarrow> 64 word list" where
  "args_at s a n = map (\<lambda>i. heap_w64 s (a +\<^sub>p int i)) [0..<n]"

definition is_32bit :: "64 word \<Rightarrow> bool" where
  "is_32bit x \<longleftrightarrow> x \<le> 0xFFFFFFFF"

text \<open>The number of arguments of each operation, or 0 for an unknown operation.\<close>

definition arity :: "64 word \<Rightarrow> nat" where
  "arity op = (if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_MINT then 4
    else if op \<in> {SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_GRANT, SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_NARROW,
      SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_DECLASSIFY} then 3
    else if op \<in> {SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_REVOKE, SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_TAINT} then 2 else 0)"

abbreviation n32 :: "64 word \<Rightarrow> 32 word" where "n32 x \<equiv> UCAST(64 \<rightarrow> 32) x"

definition decode :: "64 word \<Rightarrow> 64 word list \<Rightarrow> request option" where
  "decode op xs =
    (if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_GRANT then
      (case xs of [d, ob, r] \<Rightarrow> if is_32bit d \<and> is_32bit ob \<and> is_32bit r then Some (Grant_Req (n32 d) (n32 ob) (n32 r)) else None | _ \<Rightarrow> None)
    else if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_MINT then
      (case xs of [d, ob, r, b] \<Rightarrow> if is_32bit d \<and> is_32bit ob \<and> is_32bit r then Some (Mint_Req (n32 d) (n32 ob) (n32 r) b) else None | _ \<Rightarrow> None)
    else if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_NARROW then
      (case xs of [d, sl, r] \<Rightarrow> if is_32bit d \<and> is_32bit sl \<and> is_32bit r then Some (Narrow_Req (n32 d) (n32 sl) (n32 r)) else None | _ \<Rightarrow> None)
    else if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_REVOKE then
      (case xs of [d, sl] \<Rightarrow> if is_32bit d \<and> is_32bit sl then Some (Revoke_Req (n32 d) (n32 sl)) else None | _ \<Rightarrow> None)
    else if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_TAINT then
      (case xs of [d, l] \<Rightarrow> if is_32bit d then Some (Taint_Req (n32 d) l) else None | _ \<Rightarrow> None)
    else if op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_DECLASSIFY then
      (case xs of [d, ob, b] \<Rightarrow> if is_32bit d \<and> is_32bit ob then Some (Declassify_Req (n32 d) (n32 ob) b) else None | _ \<Rightarrow> None)
    else None)"

definition bad_request :: agentic_reply_C where
  "bad_request = agentic_reply_C (word_of_int (sint AGENTIC_BAD_REQUEST)) 0"

lemma op_words:
  "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_GRANT = 1" "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_MINT = 2"
  "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_NARROW = 3" "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_REVOKE = 4"
  "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_TAINT = 5" "SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_DECLASSIFY = 6"
  by (simp_all add: AGENTIC_OP_GRANT_def AGENTIC_OP_MINT_def AGENTIC_OP_NARROW_def AGENTIC_OP_REVOKE_def
      AGENTIC_OP_TAINT_def AGENTIC_OP_DECLASSIFY_def)

lemma args_at_simps:
  "args_at s a 2 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1)]"
  "args_at s a 3 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1), heap_w64 s (a +\<^sub>p 2)]"
  "args_at s a 4 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1), heap_w64 s (a +\<^sub>p 2), heap_w64 s (a +\<^sub>p 3)]"
proof -
  have "[0..<2] = [0, 1::nat]" "[0..<3] = [0, 1, 2::nat]" "[0..<4] = [0, 1, 2, 3::nat]" by (simp_all add: upt_conv_Cons)
  then show "args_at s a 2 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1)]"
    "args_at s a 3 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1), heap_w64 s (a +\<^sub>p 2)]"
    "args_at s a 4 = [heap_w64 s a, heap_w64 s (a +\<^sub>p 1), heap_w64 s (a +\<^sub>p 2), heap_w64 s (a +\<^sub>p 3)]"
    unfolding args_at_def by simp_all
qed

lemma decode_length: "decode op xs = Some r \<Longrightarrow> length xs = arity op"
  by (auto simp: decode_def arity_def op_words split: if_splits list.splits)

lemma length_args_at [simp]: "length (args_at s a n) = n"
  by (simp add: args_at_def)

lemma decode_none: "arity op = 0 \<or> length xs \<noteq> arity op \<Longrightarrow> decode op xs = None"
  using decode_length[of op xs] by (cases "decode op xs") (auto simp: decode_def arity_def split: if_splits)

lemma argument_count'_eq: "argument_count' op = return (of_nat (arity op))"
  unfolding argument_count'_def arity_def by simp

lemma arity_word: "(of_nat (arity op) = (0 :: 32 word)) = (arity op = 0)" "unat (of_nat (arity op) :: 32 word) = arity op"
  unfolding arity_def by simp_all

text \<open>A request with the wrong number of arguments is refused before the code reads any of them.\<close>

lemma run_early:
  fixes A F :: "(unit, agentic_reply_C, lifted_globals) spec_monad"
  shows "Q \<Longrightarrow> run (do {
      _ \<leftarrow> guard (\<lambda>s. \<not> Q \<longrightarrow> G s);
      ret \<leftarrow> gets (\<lambda>s. Q \<or> H s);
      condition (\<lambda>s. \<not> (\<not> ret \<or> False)) A F
    }) s = run A s"
  by (simp add: run_bind run_guard run_condition)

lemma run_return_bind: "run (return x \<bind> f) s = run (f x) s"
  by (simp add: run_bind)

section \<open>The function runs what the message asks for\<close>

lemma agentic_dispatch'_runs:
  assumes v: "unat count = arity op \<Longrightarrow> \<forall>i < arity op. IS_VALID(64 word) s (a +\<^sub>p int i)"
  shows "run (agentic_dispatch' m op a count) s =
    run (case decode op (args_at s a (unat count)) of None \<Rightarrow> return bad_request | Some r \<Rightarrow> request_call m r) s"
proof (cases "arity op \<noteq> 0 \<and> unat count = arity op")
  case False
  then have bad: "(of_nat (arity op) = (0 :: 32 word) \<or> count \<noteq> of_nat (arity op)) = True"
    using arity_word[of op] by auto
  have "decode op (args_at s a (unat count)) = None" using False by (intro decode_none) auto
  then show ?thesis
    unfolding agentic_dispatch'_def argument_count'_eq run_return_bind
    by (simp only: option.case, subst run_early) (use bad in \<open>simp_all add: reply'_def bad_request_def\<close>)
next
  case True
  then have c: "unat count = arity op" and nz: "arity op \<noteq> 0" by auto
  have vs: "\<And>i. i < arity op \<Longrightarrow> IS_VALID(64 word) s (a +\<^sub>p int i)" using v[OF c] by blast
  have cw: "count = of_nat (arity op)" using c by (metis word_unat.Rep_inverse)
  consider "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_GRANT" | "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_MINT"
    | "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_NARROW" | "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_REVOKE"
    | "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_TAINT" | "op = SCAST(32 signed \<rightarrow> 64) AGENTIC_OP_DECLASSIFY"
    using nz unfolding arity_def by (auto split: if_splits)
  then show ?thesis
    unfolding agentic_dispatch'_def argument_count'_eq reply'_def bad_request_def c unfolding cw
    apply cases
    using vs[of 0] vs[of 1] vs[of 2] vs[of 3]
    apply (simp_all add: op_words arity_def args_at_simps decode_def run_bind run_guard run_condition is_32bit_def flip: linorder_not_le)
    done
qed

text \<open>
  The caller must pass a pointer to as many words as the operation takes. It need not do so when the
  message has another length, because the code then reads none of them.
\<close>

definition readable :: "lifted_globals \<Rightarrow> 64 word ptr \<Rightarrow> 64 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "readable s a op count \<longleftrightarrow> (unat count = arity op \<longrightarrow> (\<forall>i < arity op. IS_VALID(64 word) s (a +\<^sub>p int i)))"

lemma runs_to_same_run: "run f s = run g s \<Longrightarrow> g \<bullet> s \<lbrace> Q \<rbrace> \<Longrightarrow> f \<bullet> s \<lbrace> Q \<rbrace>"
  by (simp add: runs_to.rep_eq)

text \<open>
  The two sides are equal as programs. A theorem about an operation therefore holds for every message
  that asks for it, whether platform calls succeed or not.
\<close>

theorem dispatch_runs:
  assumes "readable s a op count"
  shows "run (agentic_dispatch' m op a count) s =
    run (case decode op (args_at s a (unat count)) of None \<Rightarrow> return bad_request | Some r \<Rightarrow> request_call m r) s"
  by (rule agentic_dispatch'_runs) (use assms in \<open>simp add: readable_def\<close>)

theorem message_malformed:
  assumes "readable s a op count" and "decode op (args_at s a (unat count)) = None"
  shows "agentic_dispatch' m op a count \<bullet> s \<lbrace> \<lambda>Res rep s'. s' = s \<and> status_C rep = AGENTIC_BAD_REQUEST \<and> value_C rep = 0 \<rbrace>"
  by (rule runs_to_same_run[OF dispatch_runs[OF assms(1)]], simp only: assms(2) option.case, runs_to_vcg)
    (simp_all add: bad_request_def)

text \<open>
  Any message, malformed or not, keeps the invariant that holds when platform calls fail. So every
  domain that the monitor has not given up on stays within its taint.
\<close>

theorem message_safe:
  assumes "readable s a op count" and "safe_inv stp m s"
  shows "agentic_dispatch' m op a count \<bullet> s \<lbrace> \<lambda>Res _ t. safe_inv stp m t \<rbrace>"
proof (rule runs_to_same_run[OF dispatch_runs[OF assms(1)]], cases "decode op (args_at s a (unat count))")
  case None
  show "(case decode op (args_at s a (unat count)) of None \<Rightarrow> return bad_request | Some r \<Rightarrow> request_call m r) \<bullet> s
      \<lbrace> \<lambda>Res _ t. safe_inv stp m t \<rbrace>"
    unfolding None option.case by runs_to_vcg (rule assms(2))
next
  case (Some r)
  show "(case decode op (args_at s a (unat count)) of None \<Rightarrow> return bad_request | Some r \<Rightarrow> request_call m r) \<bullet> s
      \<lbrace> \<lambda>Res _ t. safe_inv stp m t \<rbrace>"
    unfolding Some option.case by (rule request_safe[OF assms(2)])
qed

corollary message_within_taint:
  assumes "readable s a op count" and "safe_inv stp m s"
  shows "agentic_dispatch' m op a count \<bullet> s \<lbrace> \<lambda>Res _ t. \<forall>pd < pd_cnt t m.
    failed_C (get_c_pd t m pd) = 0 \<or> stp \<and> plat_running (phantom_machine_state_'' t) pd \<longrightarrow> within_taint m t pd \<rbrace>"
  by (rule runs_to_weaken[OF message_safe[OF assms]])
    (auto intro: safe_inv_within_taint split: exception_or_result_splits)

end

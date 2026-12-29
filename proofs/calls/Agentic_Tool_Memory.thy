(*
 * What the proofs about the tool servers share: how a write changes what is read from memory.
 *)

theory Agentic_Tool_Memory
  imports AutoCorres2_Main.AutoCorres_Main
begin

lemma h_val_same:
  fixes p :: "'a :: mem_type ptr"
  shows "(\<And>a. a \<in> ptr_span p \<Longrightarrow> m a = m' a) \<Longrightarrow> h_val m p = h_val m' p"
  unfolding h_val_def by (rule arg_cong[where f=from_bytes], rule heap_list_h_eq2) auto

lemma other_byte: "a \<notin> ptr_span p \<Longrightarrow> heap_update p v m a = m a" for p :: "'a :: mem_type ptr"
  by (simp add: heap_update_def heap_update_nmem_same)

lemma h_val_byte: "h_val m (p :: 8 word ptr) = m (ptr_val p)"
  by (simp add: h_val_def from_bytes_def typ_info_word word_rcat_bl)

lemma h_val_apart:
  fixes p :: "'a :: mem_type ptr" and q :: "'b :: mem_type ptr"
  shows "ptr_span p \<inter> ptr_span q = {} \<Longrightarrow> h_val (heap_update q v m) p = h_val m p"
    "ptr_span p \<inter> {x ..+ length b} = {} \<Longrightarrow> h_val (heap_update_list x b m) p = h_val m p"
  by (rule h_val_same, rule other_byte, blast) (rule h_val_same, rule heap_update_nmem_same, blast)

lemma request_parts: "request AND 0xFF = request mod 256" "request >> 8 = request div 256" for request :: "64 word"
  using take_bit_eq_mask[of 8 request] take_bit_eq_mod[of 8 request] drop_bit_eq_div[of 8 request]
  by (simp_all add: mask_eq_decr_exp shiftr_def)

lemma unat_step: "i < (n :: 64 word) \<Longrightarrow> unat (i + 1) = Suc (unat i)"
  using unat_Suc2 by (metis add.commute word_not_simps(3) max_word_not_less word_order.extremum_strict less_is_non_zero_p1 unatSuc)

end

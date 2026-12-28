(*
 * What must stay true of the monitor and the kernel when a platform call fails, stated about a
 * summary of the C state. Nothing here mentions the C code.
 *)

theory Agentic_C_Failure_View
  imports "Word_Lib.More_Word"
begin

unbundle bit_operations_syntax

section \<open>A summary of the state\<close>

text \<open>
  The fields that the safety property is about, as plain functions. A domain, a slot or an object
  is given by its index. \<open>v_caps\<close>, \<open>v_access\<close> and \<open>v_run\<close> are what the kernel has, and the others
  are the monitor's own tables. \<open>v_buf\<close>, \<open>v_mem\<close> and \<open>v_open\<close> give an object's kind: a buffer, a
  buffer or a store, and a sanitiser.
\<close>

record view =
  v_pds    :: "32 word"
  v_obs    :: "32 word"
  v_stop   :: bool
  v_taint  :: "32 word \<Rightarrow> 64 word"
  v_slots  :: "32 word \<Rightarrow> 32 word"
  v_failed :: "32 word \<Rightarrow> bool"
  v_susp   :: "32 word \<Rightarrow> 32 word"
  v_live   :: "32 word \<Rightarrow> 32 word \<Rightarrow> bool"
  v_obj    :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word"
  v_rights :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word"
  v_buf    :: "32 word \<Rightarrow> bool"
  v_mem    :: "32 word \<Rightarrow> bool"
  v_open   :: "32 word \<Rightarrow> bool"
  v_label  :: "32 word \<Rightarrow> 64 word"
  v_clear  :: "32 word \<Rightarrow> 64 word"
  v_server :: "32 word \<Rightarrow> 32 word"
  v_mapped :: "32 word \<Rightarrow> 32 word \<Rightarrow> bool"
  v_run    :: "32 word \<Rightarrow> bool"
  v_caps   :: "32 word \<Rightarrow> 32 word \<Rightarrow> (32 word \<times> 32 word \<times> 32 word) option"
  v_access :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word"

definition within :: "'a::len word \<Rightarrow> 'a word \<Rightarrow> bool" where
  "within x y \<longleftrightarrow> x AND NOT y = 0"

lemma within_bits: "within x y \<longleftrightarrow> (\<forall>n < LENGTH('a). bit x n \<longrightarrow> bit y n)" for x y :: "'a::len word"
  unfolding within_def by (auto simp: bit_eq_iff bit_simps)

lemma within_refl [simp]: "within x x"
  and within_0 [simp]: "within 0 x"
  and within_and [simp]: "within (x AND y) x" "within (y AND x) x"
  by (simp_all add: within_bits bit_simps)

lemma within_trans: "within x y \<Longrightarrow> within y z \<Longrightarrow> within x z"
  by (simp add: within_bits)

lemma within_meets: "within x y \<Longrightarrow> x AND k \<noteq> 0 \<Longrightarrow> y AND k \<noteq> 0"
  by (auto simp: within_bits bit_eq_iff bit_simps)

section \<open>The property\<close>

text \<open>May a domain with this taint hold \<open>write\<close> or \<open>call\<close> on the object? This is I5.\<close>

definition vadm :: "view \<Rightarrow> 32 word \<Rightarrow> 64 word \<Rightarrow> bool" where
  "vadm v ob t \<longleftrightarrow> (v_mem v ob \<longrightarrow> t AND NOT (v_label v ob) = 0) \<and> t AND NOT (v_clear v ob) = 0"

definition slot_in :: "view \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "slot_in v pd sl \<longleftrightarrow> 1 \<le> sl \<and> sl \<le> v_slots v pd"

text \<open>
  The kernel gives the domain no \<open>write\<close> or \<open>call\<close> that its taint rules out, through a capability
  or through a buffer that is mapped for it. A server's access to its own buffer is set up at boot
  and is left out, as in \<open>kernel_rel\<close>.
\<close>

definition kernel_safe :: "view \<Rightarrow> 32 word \<Rightarrow> bool" where
  "kernel_safe v pd \<longleftrightarrow>
    (\<forall>sl ob r b. slot_in v pd sl \<longrightarrow> v_caps v pd sl = Some (ob, r, b) \<longrightarrow> r AND 6 \<noteq> 0 \<longrightarrow>
      vadm v ob (v_taint v pd)) \<and>
    (\<forall>ob < v_obs v. v_buf v ob \<longrightarrow> pd \<noteq> v_server v ob \<longrightarrow> v_access v ob pd AND 2 \<noteq> 0 \<longrightarrow>
      vadm v ob (v_taint v pd))"

section \<open>The invariant\<close>

text \<open>These hold at every point, and also for a domain that has failed.\<close>

definition vstruct :: "view \<Rightarrow> bool" where
  "vstruct v \<longleftrightarrow> v_pds v \<le> 16 \<and> v_obs v \<le> 32 \<and> (\<forall>ob. v_buf v ob \<longrightarrow> v_mem v ob) \<and>
    (\<forall>ob < v_obs v. v_open v ob \<longrightarrow> \<not> v_mem v ob \<and> v_clear v ob = - 1) \<and>
    (\<forall>q < v_pds v. v_slots v q \<le> 64 \<and>
      (v_stop v \<and> (v_failed v q \<or> v_susp v q \<noteq> 0) \<longrightarrow> \<not> v_run v q) \<and>
      (\<forall>sl. slot_in v q sl \<longrightarrow> v_obj v q sl < v_obs v \<and>
        (\<forall>ob r b. v_caps v q sl = Some (ob, r, b) \<longrightarrow>
          v_live v q sl \<and> ob = v_obj v q sl \<and> within r (v_rights v q sl))) \<and>
      (\<forall>ob < v_obs v. v_buf v ob \<and> q \<noteq> v_server v ob \<and> \<not> v_mapped v ob q \<longrightarrow> v_access v ob q = 0))"

text \<open>Some live grant gives the domain \<open>write\<close> on the object.\<close>

definition writes :: "view \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "writes v pd ob \<longleftrightarrow>
    (\<exists>sl. slot_in v pd sl \<and> v_live v pd sl \<and> v_obj v pd sl = ob \<and> v_rights v pd sl AND 2 \<noteq> 0)"

definition map_ok :: "view \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "map_ok v pd ob \<longleftrightarrow> (v_buf v ob \<and> pd \<noteq> v_server v ob \<and> v_access v ob pd AND 2 \<noteq> 0 \<longrightarrow> writes v pd ob)"

definition maps_ok :: "view \<Rightarrow> 32 word \<Rightarrow> bool" where
  "maps_ok v pd \<longleftrightarrow> (\<forall>ob < v_obs v. map_ok v pd ob)"

definition slot_ok :: "view \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "slot_ok v pd sl \<longleftrightarrow> (v_live v pd sl \<and> v_rights v pd sl AND 6 \<noteq> 0 \<longrightarrow> vadm v (v_obj v pd sl) (v_taint v pd))"

definition slots_ok :: "view \<Rightarrow> 32 word \<Rightarrow> bool" where
  "slots_ok v pd \<longleftrightarrow> (\<forall>sl. slot_in v pd sl \<longrightarrow> slot_ok v pd sl)"

definition vgood :: "view \<Rightarrow> 32 word \<Rightarrow> bool" where
  "vgood v pd \<longleftrightarrow> v_susp v pd = 0 \<and> (\<not> v_failed v pd \<longrightarrow> slots_ok v pd \<and> maps_ok v pd)"

definition vinv :: "view \<Rightarrow> bool" where
  "vinv v \<longleftrightarrow> vstruct v \<and> (\<forall>q < v_pds v. vgood v q)"

lemma two_six: "r AND 2 \<noteq> 0 \<Longrightarrow> r AND 6 \<noteq> 0" for r :: "32 word"
  using within_meets[of 2 6 r] by (simp add: within_def and.commute)

text \<open>A sanitiser admits every label.\<close>

lemma vstruct_open: "vstruct v \<Longrightarrow> ob < v_obs v \<Longrightarrow> v_open v ob \<Longrightarrow> vadm v ob t"
  unfolding vstruct_def vadm_def by simp

lemma vstruct_slot:
  assumes "vstruct v" "q < v_pds v" "slot_in v q sl"
  shows "v_obj v q sl < v_obs v"
    and "v_caps v q sl = Some (ob, r, b) \<Longrightarrow> v_live v q sl \<and> ob = v_obj v q sl \<and> within r (v_rights v q sl)"
  using assms unfolding vstruct_def by blast+

theorem vinv_unfailed_safe:
  assumes inv: "vinv v" and q: "q < v_pds v" and up: "\<not> v_failed v q"
  shows "kernel_safe v q"
proof -
  have st: "vstruct v" and ok: "slots_ok v q" "maps_ok v q"
    using inv q up unfolding vinv_def vgood_def by simp_all
  have "vadm v ob (v_taint v q)"
    if "slot_in v q sl" "v_caps v q sl = Some (ob, r, b)" "r AND 6 \<noteq> 0" for sl ob r b
    using vstruct_slot(2)[OF st q that(1,2)] that ok(1) within_meets
    unfolding slots_ok_def slot_ok_def by blast
  moreover have "vadm v ob (v_taint v q)"
    if "ob < v_obs v" "v_buf v ob" "q \<noteq> v_server v ob" "v_access v ob q AND 2 \<noteq> 0" for ob
    using that ok two_six unfolding slots_ok_def slot_ok_def maps_ok_def map_ok_def writes_def by blast
  ultimately show ?thesis unfolding kernel_safe_def by blast
qed

text \<open>If a domain can always be stopped, then one that can run has not failed.\<close>

theorem vinv_running_safe:
  assumes "vinv v" "q < v_pds v" "v_stop v" "v_run v q"
  shows "kernel_safe v q"
  using assms vinv_unfailed_safe unfolding vinv_def vstruct_def by blast

section \<open>What a change to one domain may do\<close>

text \<open>
  \<open>loses pd d t v w\<close> says that \<open>w\<close> comes from \<open>v\<close> by taking rights from the domain \<open>pd\<close>, stopping it
  \<open>d\<close> more times and adding the labels \<open>t\<close> to its taint.
\<close>

definition same_setup :: "view \<Rightarrow> view \<Rightarrow> bool" where
  "same_setup v w \<longleftrightarrow> v_pds w = v_pds v \<and> v_obs w = v_obs v \<and> v_stop w = v_stop v \<and>
    v_buf w = v_buf v \<and> v_mem w = v_mem v \<and> v_open w = v_open v \<and> v_label w = v_label v \<and> v_clear w = v_clear v \<and>
    v_server w = v_server v"

definition same_pd :: "32 word \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "same_pd q v w \<longleftrightarrow> v_taint w q = v_taint v q \<and> v_slots w q = v_slots v q \<and> v_failed w q = v_failed v q \<and>
    v_susp w q = v_susp v q \<and> v_live w q = v_live v q \<and> v_obj w q = v_obj v q \<and>
    v_rights w q = v_rights v q \<and> v_run w q = v_run v q \<and> v_caps w q = v_caps v q \<and>
    (\<forall>ob. v_mapped w ob q = v_mapped v ob q \<and> v_access w ob q = v_access v ob q)"

definition loses :: "32 word \<Rightarrow> 32 word \<Rightarrow> 64 word \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "loses pd d t v w \<longleftrightarrow> same_setup v w \<and> (\<forall>q. q \<noteq> pd \<longrightarrow> same_pd q v w) \<and>
    v_slots w pd = v_slots v pd \<and> v_live w pd = v_live v pd \<and> v_obj w pd = v_obj v pd \<and>
    v_susp w pd = v_susp v pd + d \<and> v_taint w pd = v_taint v pd OR t \<and>
    (v_failed v pd \<longrightarrow> v_failed w pd) \<and> (\<forall>sl. within (v_rights w pd sl) (v_rights v pd sl))"

text \<open>
  No grant of a buffer or a store changes, and no mapping gains \<open>write\<close> that a grant does not give.
\<close>

definition keeps_maps :: "32 word \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "keeps_maps pd v w \<longleftrightarrow>
    (\<forall>sl. slot_in v pd sl \<longrightarrow> v_mem v (v_obj v pd sl) \<longrightarrow> v_rights w pd sl = v_rights v pd sl) \<and>
    (\<forall>ob < v_obs v. v_buf v ob \<longrightarrow> pd \<noteq> v_server v ob \<longrightarrow> v_access w ob pd AND 2 \<noteq> 0 \<longrightarrow>
      v_access v ob pd AND 2 \<noteq> 0 \<or> writes w pd ob)"

text \<open>Only whether the domain runs, and how the monitor counts that, has changed.\<close>

definition only_stops :: "32 word \<Rightarrow> 32 word \<Rightarrow> view \<Rightarrow> view \<Rightarrow> bool" where
  "only_stops pd d v w \<longleftrightarrow> (\<exists>f r. (v_failed v pd \<longrightarrow> f) \<and>
    w = v\<lparr>v_susp := (v_susp v)(pd := v_susp v pd + d), v_failed := (v_failed v)(pd := f),
          v_run := (v_run v)(pd := r)\<rparr>)"

lemma same_setup_refl [simp]: "same_setup v v" unfolding same_setup_def by simp
lemma same_setup_trans: "same_setup v w \<Longrightarrow> same_setup w x \<Longrightarrow> same_setup v x"
  unfolding same_setup_def by simp
lemma same_pd_refl [simp]: "same_pd q v v" unfolding same_pd_def by simp
lemma same_pd_trans: "same_pd q v w \<Longrightarrow> same_pd q w x \<Longrightarrow> same_pd q v x"
  unfolding same_pd_def by simp

lemma loses_refl [simp]: "loses pd 0 0 v v" unfolding loses_def by simp

lemma loses_trans:
  "loses pd d t v w \<Longrightarrow> loses pd d' t' w x \<Longrightarrow> loses pd (d + d') (t OR t') v x"
  unfolding loses_def by (auto simp: or.assoc add.assoc intro: same_setup_trans same_pd_trans within_trans)

lemma loses_trans0:
  "loses pd d t v w \<Longrightarrow> loses pd 0 0 w x \<Longrightarrow> loses pd d t v x"
  "loses pd 0 0 v w \<Longrightarrow> loses pd d t w x \<Longrightarrow> loses pd d t v x"
  using loses_trans[of pd d t v w 0 0 x] loses_trans[of pd 0 0 v w d t x] by simp_all

lemma losesD:
  assumes "loses pd d t v w"
  shows "v_pds w = v_pds v" "v_obs w = v_obs v" "v_stop w = v_stop v" "v_buf w = v_buf v"
    "v_mem w = v_mem v" "v_label w = v_label v" "v_clear w = v_clear v" "v_server w = v_server v"
    "v_live w = v_live v" "v_obj w = v_obj v" "v_slots w = v_slots v"
    "v_susp w pd = v_susp v pd + d" "v_taint w pd = v_taint v pd OR t"
    "v_failed v pd \<Longrightarrow> v_failed w pd" "within (v_rights w pd sl) (v_rights v pd sl)"
    "slot_in w = slot_in v"
proof -
  have eq: "f = g" if "\<And>q. q \<noteq> pd \<Longrightarrow> f q = g q" "f pd = g pd" for f g :: "32 word \<Rightarrow> 'b"
    using that by (metis ext)
  show s: "v_slots w = v_slots v" by (rule eq) (use assms in \<open>auto simp: loses_def same_pd_def\<close>)
  show "v_live w = v_live v" "v_obj w = v_obj v"
    by (rule eq; use assms in \<open>auto simp: loses_def same_pd_def\<close>)+
  show "slot_in w = slot_in v" by (intro ext) (simp add: slot_in_def s)
qed (use assms in \<open>auto simp: loses_def same_setup_def\<close>)

lemma loses_other: "loses pd d t v w \<Longrightarrow> q \<noteq> pd \<Longrightarrow> same_pd q v w"
  unfolding loses_def by blast

lemma keeps_maps_refl [simp]: "keeps_maps pd v v" unfolding keeps_maps_def by simp

lemma keeps_maps_trans:
  assumes l: "loses pd d t v w" "loses pd d' t' w x" and k: "keeps_maps pd v w" "keeps_maps pd w x"
    and st: "vstruct v"
  shows "keeps_maps pd v x"
proof -
  note a = losesD[OF l(1)] and b = losesD[OF l(2)]
  have mem: "v_mem v ob" if "v_buf v ob" for ob using st that unfolding vstruct_def by blast
  have wr: "writes x pd ob" if "writes w pd ob" "v_buf v ob" for ob
    using that k(2) mem unfolding writes_def keeps_maps_def a b by metis
  show ?thesis
    using k wr unfolding keeps_maps_def a b by metis
qed

lemma only_stops_loses: "only_stops pd d v w \<Longrightarrow> loses pd d 0 v w \<and> keeps_maps pd v w"
  unfolding only_stops_def
  by (auto simp: loses_def keeps_maps_def same_setup_def same_pd_def)

lemma only_stops_refl [simp]: "only_stops pd 0 v v"
  unfolding only_stops_def by (intro exI[of _ "v_failed v pd"] exI[of _ "v_run v pd"]) simp

lemma only_stops_trans:
  assumes "only_stops pd d v w" "only_stops pd d' w x"
  shows "only_stops pd (d + d') v x"
proof -
  obtain f r where w: "v_failed v pd \<longrightarrow> f" "w = v\<lparr>v_susp := (v_susp v)(pd := v_susp v pd + d),
      v_failed := (v_failed v)(pd := f), v_run := (v_run v)(pd := r)\<rparr>"
    using assms(1) unfolding only_stops_def by blast
  obtain f' r' where x: "v_failed w pd \<longrightarrow> f'" "x = w\<lparr>v_susp := (v_susp w)(pd := v_susp w pd + d'),
      v_failed := (v_failed w)(pd := f'), v_run := (v_run w)(pd := r')\<rparr>"
    using assms(2) unfolding only_stops_def by blast
  show ?thesis unfolding only_stops_def
    using w(1) x(1) by (intro exI[of _ f'] exI[of _ r']) (simp add: w(2) x(2) add.assoc)
qed

lemma only_stopsD:
  assumes "only_stops pd d v w"
  shows "v_rights w = v_rights v" "v_access w = v_access v" "v_caps w = v_caps v" "v_mapped w = v_mapped v"
    "v_taint w = v_taint v" "writes w = writes v" "map_ok w = map_ok v" "slot_in w = slot_in v"
    "vadm w = vadm v" "slots_ok w = slots_ok v" "maps_ok w = maps_ok v"
proof -
  obtain f r where w: "w = v\<lparr>v_susp := (v_susp v)(pd := v_susp v pd + d), v_failed := (v_failed v)(pd := f),
      v_run := (v_run v)(pd := r)\<rparr>" using assms unfolding only_stops_def by blast
  show "v_rights w = v_rights v" "v_access w = v_access v" "v_caps w = v_caps v" "v_mapped w = v_mapped v"
    "v_taint w = v_taint v" by (simp_all add: w)
  show a: "slot_in w = slot_in v" "vadm w = vadm v" by (intro ext, simp add: w slot_in_def vadm_def)+
  show b: "writes w = writes v" by (intro ext) (simp add: writes_def a, simp add: w)
  show c: "map_ok w = map_ok v" by (intro ext) (simp add: map_ok_def b, simp add: w)
  show "slots_ok w = slots_ok v" by (intro ext) (simp add: slots_ok_def slot_ok_def a, simp add: w)
  show "maps_ok w = maps_ok v" by (intro ext) (simp add: maps_ok_def c, simp add: w)
qed

lemma loses_vadm: "loses pd d t v w \<Longrightarrow> vadm w = vadm v"
  by (intro ext) (simp add: vadm_def losesD)

lemma loses_slot_ok:
  assumes "loses pd d 0 v w" "slot_ok v pd sl"
  shows "slot_ok w pd sl"
  using assms(2) within_meets[OF losesD(15)[OF assms(1)]]
  unfolding slot_ok_def losesD(9,10,13)[OF assms(1)] loses_vadm[OF assms(1)] by auto

lemma loses_slots_ok: "loses pd d 0 v w \<Longrightarrow> slots_ok v pd \<Longrightarrow> slots_ok w pd"
  unfolding slots_ok_def using loses_slot_ok losesD(16) by metis

lemma keeps_maps_map_ok:
  assumes l: "loses pd d t v w" and k: "keeps_maps pd v w" and st: "vstruct v"
    and ob: "ob < v_obs v" and ok: "map_ok v pd ob"
  shows "map_ok w pd ob"
proof -
  note a = losesD[OF l]
  have mem: "v_mem v ob" if "v_buf v ob" using st that unfolding vstruct_def by blast
  have "writes w pd ob" if "writes v pd ob" "v_buf v ob"
    using that k mem unfolding writes_def keeps_maps_def a by metis
  then show ?thesis using ok k ob unfolding map_ok_def keeps_maps_def a by blast
qed

lemma same_pd_good:
  assumes "same_setup v w" "same_pd q v w"
  shows "vgood w q = vgood v q"
  using assms unfolding same_setup_def same_pd_def vgood_def slots_ok_def maps_ok_def slot_ok_def map_ok_def
    writes_def slot_in_def vadm_def by simp

lemma loses_good_other: "loses pd d t v w \<Longrightarrow> q \<noteq> pd \<Longrightarrow> vgood w q = vgood v q"
  using same_pd_good unfolding loses_def by blast

text \<open>The invariant holds again once the domain that changed is in order, or has failed.\<close>

lemma vinv_after:
  assumes "vinv v" "loses pd d t v w" "vstruct w" "vgood w pd"
  shows "vinv w"
  using assms loses_good_other[OF assms(2)] losesD(1)[OF assms(2)] unfolding vinv_def by metis

section \<open>Single steps\<close>

lemma vstruct_pd_cong:
  assumes st: "vstruct v" and set: "same_setup v w" and oth: "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
    and pd: "pd < v_pds v \<Longrightarrow> v_slots w pd \<le> 64 \<and>
      (v_stop w \<and> (v_failed w pd \<or> v_susp w pd \<noteq> 0) \<longrightarrow> \<not> v_run w pd) \<and>
      (\<forall>sl. slot_in w pd sl \<longrightarrow> v_obj w pd sl < v_obs w \<and>
        (\<forall>ob r b. v_caps w pd sl = Some (ob, r, b) \<longrightarrow>
          v_live w pd sl \<and> ob = v_obj w pd sl \<and> within r (v_rights w pd sl))) \<and>
      (\<forall>ob < v_obs w. v_buf w ob \<and> pd \<noteq> v_server w ob \<and> \<not> v_mapped w ob pd \<longrightarrow> v_access w ob pd = 0)"
  shows "vstruct w"
proof -
  have "v_slots w q \<le> 64 \<and>
      (v_stop w \<and> (v_failed w q \<or> v_susp w q \<noteq> 0) \<longrightarrow> \<not> v_run w q) \<and>
      (\<forall>sl. slot_in w q sl \<longrightarrow> v_obj w q sl < v_obs w \<and>
        (\<forall>ob r b. v_caps w q sl = Some (ob, r, b) \<longrightarrow>
          v_live w q sl \<and> ob = v_obj w q sl \<and> within r (v_rights w q sl))) \<and>
      (\<forall>ob < v_obs w. v_buf w ob \<and> q \<noteq> v_server w ob \<and> \<not> v_mapped w ob q \<longrightarrow> v_access w ob q = 0)"
    if q: "q < v_pds w" for q
  proof (cases "q = pd")
    case True
    then show ?thesis using pd q set unfolding same_setup_def by simp
  next
    case False
    have "q < v_pds v" using q set unfolding same_setup_def by simp
    then show ?thesis using st set oth[OF False]
      unfolding vstruct_def same_setup_def same_pd_def slot_in_def by simp
  qed
  then show ?thesis using st set unfolding vstruct_def same_setup_def by simp
qed

lemma vstruct_pd:
  assumes "vstruct v" "pd < v_pds v"
  shows "v_slots v pd \<le> 64"
    and "v_stop v \<Longrightarrow> v_failed v pd \<or> v_susp v pd \<noteq> 0 \<Longrightarrow> \<not> v_run v pd"
    and "ob < v_obs v \<Longrightarrow> v_buf v ob \<Longrightarrow> pd \<noteq> v_server v ob \<Longrightarrow> \<not> v_mapped v ob pd \<Longrightarrow> v_access v ob pd = 0"
    and "pd < 16"
proof -
  have "v_pds v \<le> 16" using assms(1) unfolding vstruct_def by simp
  with assms(2) show "pd < 16" by (rule order.strict_trans2)
qed (use assms in \<open>unfold vstruct_def, blast+\<close>)

text \<open>Stopping a domain, and letting it run or giving up on it.\<close>

lemma stop_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v"
    and r: "v_stop v \<Longrightarrow> v_susp v pd = 0 \<Longrightarrow> \<not> v_failed v pd \<Longrightarrow> \<not> r"
    and keep: "\<not> (v_susp v pd = 0 \<and> \<not> v_failed v pd) \<Longrightarrow> r = v_run v pd"
    and w: "w = v\<lparr>v_susp := (v_susp v)(pd := v_susp v pd + 1), v_run := (v_run v)(pd := r)\<rparr>"
  shows "vstruct w \<and> only_stops pd 1 v w"
proof
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st, of _ pd])
    show "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
      by (simp_all add: w same_setup_def same_pd_def)
  qed (use vstruct_pd[OF st pd] vstruct_slot[OF st pd] r keep in \<open>auto simp: w slot_in_def\<close>)
  show "only_stops pd 1 v w"
    unfolding only_stops_def w by (intro exI[of _ "v_failed v pd"] exI[of _ r]) simp
qed

lemma unstop_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v" and susp: "v_susp v pd \<noteq> 0"
    and f: "v_failed v pd \<Longrightarrow> f"
    and r: "r = v_run v pd \<or> (r \<and> v_susp v pd = 1 \<and> \<not> f)"
    and w: "w = v\<lparr>v_susp := (v_susp v)(pd := v_susp v pd - 1), v_failed := (v_failed v)(pd := f),
                   v_run := (v_run v)(pd := r)\<rparr>"
  shows "vstruct w \<and> only_stops pd (- 1) v w"
proof
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st, of _ pd])
    show "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
      by (simp_all add: w same_setup_def same_pd_def)
  qed (use vstruct_pd[OF st pd] vstruct_slot[OF st pd] r susp in \<open>auto simp: w slot_in_def\<close>)
  show "only_stops pd (- 1) v w"
    unfolding only_stops_def w using f by (intro exI[of _ f] exI[of _ r]) simp
qed

text \<open>What the kernel may be left with in one slot: nothing, or less than before.\<close>

definition less_cap :: "(32 word \<times> 32 word \<times> 32 word) option \<Rightarrow> (32 word \<times> 32 word \<times> 32 word) option \<Rightarrow> bool" where
  "less_cap c c' \<longleftrightarrow> (\<forall>ob r b. c' = Some (ob, r, b) \<longrightarrow> (\<exists>r'. c = Some (ob, r', b) \<and> within r r'))"

lemma less_cap_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v" and c: "less_cap (v_caps v pd sl) c"
    and w: "w = v\<lparr>v_caps := (v_caps v)(pd := (v_caps v pd)(sl := c))\<rparr>"
  shows "vstruct w \<and> loses pd 0 0 v w \<and> keeps_maps pd v w"
proof (intro conjI)
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st, of _ pd])
    show "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
      by (simp_all add: w same_setup_def same_pd_def)
    have "v_live v pd k \<and> ob = v_obj v pd k \<and> within r (v_rights v pd k)"
      if "slot_in v pd k" "v_caps w pd k = Some (ob, r, b)" for k ob r b
      using vstruct_slot(2)[OF st pd that(1)] that c within_trans
      unfolding w less_cap_def by (cases "k = sl") (simp, blast, simp)
    then show "v_slots w pd \<le> 64 \<and>
      (v_stop w \<and> (v_failed w pd \<or> v_susp w pd \<noteq> 0) \<longrightarrow> \<not> v_run w pd) \<and>
      (\<forall>sl. slot_in w pd sl \<longrightarrow> v_obj w pd sl < v_obs w \<and>
        (\<forall>ob r b. v_caps w pd sl = Some (ob, r, b) \<longrightarrow>
          v_live w pd sl \<and> ob = v_obj w pd sl \<and> within r (v_rights w pd sl))) \<and>
      (\<forall>ob < v_obs w. v_buf w ob \<and> pd \<noteq> v_server w ob \<and> \<not> v_mapped w ob pd \<longrightarrow> v_access w ob pd = 0)"
      using vstruct_pd[OF st pd] vstruct_slot(1)[OF st pd] by (simp add: w slot_in_def)
  qed
qed (auto simp: w loses_def keeps_maps_def same_setup_def same_pd_def)

text \<open>Setting the rights of a slot in both places.\<close>

lemma set_rights_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v"
    and w: "w = v\<lparr>v_caps := (v_caps v)(pd := (v_caps v pd)(sl :=
                     map_option (\<lambda>(ob, _, b). (ob, rs, b)) (v_caps v pd sl))),
                   v_rights := (v_rights v)(pd := (v_rights v pd)(sl := rs))\<rparr>"
  shows "vstruct w"
    and "within rs (v_rights v pd sl) \<Longrightarrow> loses pd 0 0 v w"
    and "\<not> v_mem v (v_obj v pd sl) \<Longrightarrow> keeps_maps pd v w"
    and "slot_in v pd sl \<Longrightarrow> v_obj v pd sl \<noteq> ob \<or> (v_rights v pd sl AND 2 \<noteq> 0 \<longrightarrow> rs AND 2 \<noteq> 0) \<Longrightarrow>
      map_ok v pd ob \<Longrightarrow> map_ok w pd ob"
proof -
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st, of _ pd])
    show "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
      by (simp_all add: w same_setup_def same_pd_def)
  qed (use vstruct_pd[OF st pd] vstruct_slot[OF st pd] in \<open>auto simp: w slot_in_def\<close>)
  show "loses pd 0 0 v w" if "within rs (v_rights v pd sl)"
    using that by (auto simp: w loses_def same_setup_def same_pd_def)
  show "keeps_maps pd v w" if "\<not> v_mem v (v_obj v pd sl)"
    using that by (auto simp: w keeps_maps_def)
  show "map_ok w pd ob" if "slot_in v pd sl" "v_obj v pd sl \<noteq> ob \<or> (v_rights v pd sl AND 2 \<noteq> 0 \<longrightarrow> rs AND 2 \<noteq> 0)"
      "map_ok v pd ob"
  proof -
    have "writes w pd ob" if wr: "writes v pd ob"
    proof -
      obtain k where "slot_in v pd k" "v_live v pd k" "v_obj v pd k = ob" "v_rights v pd k AND 2 \<noteq> 0"
        using wr unfolding writes_def by blast
      then show ?thesis using \<open>_ \<or> _\<close> unfolding writes_def by (intro exI[of _ k]) (auto simp: w slot_in_def)
    qed
    then show ?thesis using \<open>map_ok v pd ob\<close> unfolding map_ok_def by (simp add: w)
  qed
qed

text \<open>Taking a slot away in both places.\<close>

lemma drop_slot_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v"
    and w: "w = v\<lparr>v_caps := (v_caps v)(pd := (v_caps v pd)(sl := None)),
                   v_live := (v_live v)(pd := (v_live v pd)(sl := False))\<rparr>"
  shows "vstruct w"
    and "slots_ok v pd \<Longrightarrow> slots_ok w pd"
    and "v_obj v pd sl \<noteq> ob \<or> v_rights v pd sl AND 2 = 0 \<Longrightarrow> map_ok v pd ob \<Longrightarrow> map_ok w pd ob"
    and "q \<noteq> pd \<Longrightarrow> vgood w q = vgood v q"
proof -
  have s: "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
    by (simp_all add: w same_setup_def same_pd_def)
  show "vstruct w"
    by (rule vstruct_pd_cong[OF st s])
      (use vstruct_pd[OF st pd] vstruct_slot[OF st pd] in \<open>auto simp: w slot_in_def\<close>)
  show "slots_ok w pd" if "slots_ok v pd"
    using that by (auto simp: w slots_ok_def slot_ok_def slot_in_def vadm_def)
  show "map_ok w pd ob" if "v_obj v pd sl \<noteq> ob \<or> v_rights v pd sl AND 2 = 0" "map_ok v pd ob"
  proof -
    have "writes w pd ob" if wr: "writes v pd ob"
    proof -
      obtain k where "slot_in v pd k" "v_live v pd k" "v_obj v pd k = ob" "v_rights v pd k AND 2 \<noteq> 0"
        using wr unfolding writes_def by blast
      then show ?thesis using \<open>_ \<or> _\<close> unfolding writes_def by (intro exI[of _ k]) (auto simp: w slot_in_def)
    qed
    then show ?thesis using \<open>map_ok v pd ob\<close> unfolding map_ok_def by (simp add: w)
  qed
  show "q \<noteq> pd \<Longrightarrow> vgood w q = vgood v q" by (rule same_pd_good[OF s])
qed

text \<open>Changing a mapping, with or without a change to the monitor's own record of it.\<close>

lemma access_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v"
    and a: "within a (v_access v ob pd) \<or> (a AND 2 \<noteq> 0 \<longrightarrow> writes v pd ob)"
    and mp: "\<not> mp \<Longrightarrow> a = 0 \<or> ((\<not> v_mapped v ob pd) \<and> within a (v_access v ob pd))"
    and w: "w = v\<lparr>v_access := (v_access v)(ob := (v_access v ob)(pd := a)),
                   v_mapped := (v_mapped v)(ob := (v_mapped v ob)(pd := mp))\<rparr>"
  shows "vstruct w \<and> loses pd 0 0 v w \<and> keeps_maps pd v w"
proof (intro conjI)
  have z: "a = 0" if "within a 0" using that by (simp add: within_def)
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st, of _ pd])
    show "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
      by (simp_all add: w same_setup_def same_pd_def)
  qed (use vstruct_pd[OF st pd] vstruct_slot[OF st pd] mp z in \<open>auto simp: w slot_in_def\<close>)
  show "loses pd 0 0 v w" by (auto simp: w loses_def same_setup_def same_pd_def)
  have "writes w = writes v" by (intro ext) (simp add: w writes_def slot_in_def)
  then show "keeps_maps pd v w" using a within_meets unfolding keeps_maps_def by (auto simp: w)
qed

lemma taint_step:
  assumes st: "vstruct v"
    and w: "w = v\<lparr>v_taint := (v_taint v)(pd := v_taint v pd OR t)\<rparr>"
  shows "vstruct w \<and> loses pd 0 t v w \<and> keeps_maps pd v w"
proof (intro conjI)
  show "vstruct w" using st by (simp add: w vstruct_def slot_in_def)
qed (auto simp: w loses_def keeps_maps_def same_setup_def same_pd_def)

text \<open>A new capability in the next slot.\<close>

lemma issue_step:
  assumes st: "vstruct v" and pd: "pd < v_pds v" and ob: "ob < v_obs v" and room: "v_slots v pd < 64"
    and sl: "sl = v_slots v pd + 1"
    and w: "w = v\<lparr>v_slots := (v_slots v)(pd := sl), v_live := (v_live v)(pd := (v_live v pd)(sl := True)),
                   v_obj := (v_obj v)(pd := (v_obj v pd)(sl := ob)),
                   v_rights := (v_rights v)(pd := (v_rights v pd)(sl := rs)),
                   v_caps := (v_caps v)(pd := (v_caps v pd)(sl := Some (ob, rs, b)))\<rparr>"
  shows "vstruct w" "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
    and "slot_in w pd k \<longleftrightarrow> slot_in v pd k \<or> k = sl"
    and "slot_in v pd k \<Longrightarrow> k \<noteq> sl"
    and "slots_ok v pd \<Longrightarrow> rs AND 6 \<noteq> 0 \<longrightarrow> vadm v ob (v_taint v pd) \<Longrightarrow> slots_ok w pd"
    and "writes v pd x \<Longrightarrow> writes w pd x"
    and "map_ok v pd x \<Longrightarrow> map_ok w pd x"
proof -
  have n: "unat sl = Suc (unat (v_slots v pd))" unfolding sl
    by (rule unat_Suc2) (use room in auto)
  have r: "sl \<le> 64" using n room by (simp add: word_le_nat_alt word_less_nat_alt)
  show in_iff: "slot_in w pd k \<longleftrightarrow> slot_in v pd k \<or> k = sl" for k
    using n by (auto simp: w slot_in_def word_le_nat_alt le_Suc_eq word_unat_eq_iff)
  show ne: "slot_in v pd k \<Longrightarrow> k \<noteq> sl" for k
    using n by (auto simp: slot_in_def word_le_nat_alt)
  show s: "same_setup v w" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q v w"
    by (simp_all add: w same_setup_def same_pd_def)
  show "vstruct w"
  proof (rule vstruct_pd_cong[OF st s])
    have "v_obj w pd k < v_obs w \<and> (\<forall>ob r b. v_caps w pd k = Some (ob, r, b) \<longrightarrow>
          v_live w pd k \<and> ob = v_obj w pd k \<and> within r (v_rights w pd k))" if "slot_in w pd k" for k
      using that vstruct_slot[OF st pd, of k] ob unfolding in_iff by (cases "k = sl") (auto simp: w)
    then show "v_slots w pd \<le> 64 \<and>
      (v_stop w \<and> (v_failed w pd \<or> v_susp w pd \<noteq> 0) \<longrightarrow> \<not> v_run w pd) \<and>
      (\<forall>sl. slot_in w pd sl \<longrightarrow> v_obj w pd sl < v_obs w \<and>
        (\<forall>ob r b. v_caps w pd sl = Some (ob, r, b) \<longrightarrow>
          v_live w pd sl \<and> ob = v_obj w pd sl \<and> within r (v_rights w pd sl))) \<and>
      (\<forall>ob < v_obs w. v_buf w ob \<and> pd \<noteq> v_server w ob \<and> \<not> v_mapped w ob pd \<longrightarrow> v_access w ob pd = 0)"
      using vstruct_pd[OF st pd] r by (auto simp: w)
  qed
  show "slots_ok w pd" if "slots_ok v pd" "rs AND 6 \<noteq> 0 \<longrightarrow> vadm v ob (v_taint v pd)"
    using that unfolding slots_ok_def in_iff slot_ok_def by (auto simp: w vadm_def)
  show wr: "writes w pd x" if old: "writes v pd x" for x
  proof -
    obtain k where k: "slot_in v pd k" "v_live v pd k" "v_obj v pd k = x" "v_rights v pd k AND 2 \<noteq> 0"
      using old unfolding writes_def by blast
    then show ?thesis using ne[OF k(1)] unfolding writes_def in_iff by (intro exI[of _ k]) (auto simp: w)
  qed
  show "map_ok w pd x" if "map_ok v pd x"
    using that wr unfolding map_ok_def by (auto simp: w)
qed

end

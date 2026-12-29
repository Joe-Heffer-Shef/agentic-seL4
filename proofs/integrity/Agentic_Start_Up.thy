(*
 * If the kernel's state at the start is as the image's description says, the monitor's slots
 * hold what the plan asks for. For issue 90.
 *)

theory Agentic_Start_Up
  imports Agentic_Monitor_Plan "../calls/Agentic_Agent_Layout"
begin

text \<open>
  \<open>planned_run_keeps_plan\<close> starts from a state that is \<open>on_plan\<close>. The capDL loader makes the first
  state, from a description that lists what every slot holds. This theory proves that a state which
  is as described is \<open>on_plan\<close>, for every description that passes \<open>layout_fits\<close>.
  \<open>Agentic_Agent_Layout\<close> proves that the agent's image passes. So what is left to trust about the
  start is that the loader does what the description says, and not that this is what the monitor
  needs.
\<close>

section \<open>A state that is as described\<close>

text \<open>
  \<open>place_of\<close> says where in memory the kernel keeps each thing of the description. \<open>is_cap\<close> compares a
  capability with an entry of the description, apart from its badge.
\<close>

fun right_of :: "access \<Rightarrow> rights" where
  "right_of access.Receive = AllowRead"
| "right_of access.Send = AllowWrite"
| "right_of access.Grant = AllowGrant"
| "right_of access.Grant_Reply = AllowGrantReply"

fun is_cap :: "layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> thing \<times> access list \<Rightarrow> cap \<Rightarrow> bool" where
  "is_cap l place_of (The_Monitor, _) c = (c = ThreadCap (place_of The_Monitor))"
| "is_cap l place_of (Its_CNode, _) c = (c = own_cspace (place_of Its_CNode) (monitor_bits l))"
| "is_cap l place_of (Thread_of d, _) c = (c = ThreadCap (place_of (Thread_of d)))"
| "is_cap l place_of (Space_of d, _) c = (\<exists>a. c = ArchObjectCap a)"
| "is_cap l place_of (CNode_number k, _) c =
     (c = CNodeCap (place_of (CNode_number k)) (size_bits (cnodes l ! k)) [])"
| "is_cap l place_of (Endpoint_number n, rights) c =
     (\<exists>b. c = EndpointCap (place_of (Endpoint_number n)) b (right_of ` set rights))"
| "is_cap l place_of (Notification_number n, rights) c =
     (\<exists>b. c = NotificationCap (place_of (Notification_number n)) b (right_of ` set rights))"
| "is_cap l place_of (Page_number n, _) c =
     (\<exists>R sz dev m. c = ArchObjectCap (AARCH64_A.FrameCap (place_of (Page_number n)) R sz dev m))"
| "is_cap l place_of (Device_of n, _) c = (\<exists>irq. c = IRQHandlerCap irq)"

text \<open>A CNode has \<open>2 ^ bits\<close> slots. Each holds what the list says, or nothing.\<close>

definition slots_as_described :: "layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> slot_list \<Rightarrow> det_state \<Rightarrow> bool" where
  "slots_as_described l place_of cn bits held s \<longleftrightarrow>
     (\<forall>i c. caps_of_state s (cn, i) = Some c \<longrightarrow> length i = bits)
   \<and> (\<forall>p < 2 ^ bits. \<exists>c. caps_of_state s (cn, place bits p) = Some c
        \<and> (case map_of held (unat p) of None \<Rightarrow> c = NullCap | Some h \<Rightarrow> is_cap l place_of h c))"

text \<open>
  Each domain is an untrusted party with one thread, and with the CNodes that the description gives
  it. The monitor and its CNode do not belong to an untrusted party, and neither does an endpoint.
\<close>

definition parties_as_described :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> det_state \<Rightarrow> bool" where
  "parties_as_described aag U l place_of s \<longleftrightarrow>
     (let party = \<lambda>x. pasObjectAbs aag (place_of x) in
       party The_Monitor \<notin> U \<and> party Its_CNode \<notin> U
     \<and> (\<forall>p. ep_at p s \<longrightarrow> pasObjectAbs aag p \<notin> U)
     \<and> (\<forall>t. tcb_at t s \<and> pasObjectAbs aag t = party The_Monitor \<longrightarrow> t = place_of The_Monitor)
     \<and> (\<forall>k < length (cnodes l). party (CNode_number k) = party (Thread_of (owner (cnodes l ! k))))
     \<and> (\<forall>d < domains l. party (Thread_of d) \<in> U
         \<and> (\<forall>t. tcb_at t s \<and> pasObjectAbs aag t = party (Thread_of d) \<longrightarrow> t = place_of (Thread_of d))
         \<and> (\<forall>q i c. pasObjectAbs aag q = party (Thread_of d) \<and> \<not> tcb_at q s \<and> caps_of_state s (q, i) = Some c
              \<longrightarrow> (\<exists>k < length (cnodes l). owner (cnodes l ! k) = d \<and> q = place_of (CNode_number k)))))"

text \<open>
  The loader copies every capability from a slot of its own CNode, so a capability that was derived
  from another was derived from one there.
\<close>

definition derived_from_loader :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> obj_ref \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "derived_from_loader aag U cn loader s \<longleftrightarrow>
     loader \<noteq> cn \<and> \<not> tcb_at loader s \<and> pasObjectAbs aag loader \<notin> U
   \<and> (\<forall>slot parent. cdt s slot = Some parent \<longrightarrow> fst parent = loader)"

definition as_described :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "as_described aag U l place_of loader s \<longleftrightarrow>
     tcb_at (place_of The_Monitor) s
   \<and> caps_of_state s (place_of The_Monitor, tcb_cnode_index 0) = Some (own_cspace (place_of Its_CNode) (monitor_bits l))
   \<and> slots_as_described l place_of (place_of Its_CNode) (monitor_bits l) (monitor_holds l) s
   \<and> (\<forall>k < length (cnodes l). slots_as_described l place_of (place_of (CNode_number k))
        (size_bits (cnodes l ! k)) (holds (cnodes l ! k)) s)
   \<and> parties_as_described aag U l place_of s
   \<and> derived_from_loader aag U (place_of Its_CNode) loader s"

section \<open>Endpoints are channels\<close>

text \<open>
  \<open>on_plan\<close> asks that the party of an endpoint has no grant right to itself. This follows from two
  of the plain conditions of the integrity theorem.
\<close>

lemma endpoint_channel:
  assumes "invs s" "Arch.no_grant s" "Arch.channels_apart aag s" "ep_at p s" "pasObjectAbs aag p \<notin> U"
  shows "pasObjectAbs aag p \<in> channels aag U s"
proof -
  let ?c = "pasObjectAbs aag p"
  have "(?c, Types.Grant, ?c) \<notin> auth_graph_map (pasObjectAbs aag) (state_objs_to_policy s)"
  proof
    assume "(?c, Types.Grant, ?c) \<in> auth_graph_map (pasObjectAbs aag) (state_objs_to_policy s)"
    then obtain x y where e: "(x, Types.Grant, y) \<in> state_objs_to_policy s" "pasObjectAbs aag x = ?c"
      unfolding auth_graph_map_def by auto
    from Arch.grant_only_own[OF e(1) assms(1,2)] show False
      using assms(3,4) e(2) unfolding Arch.channels_apart_def by blast
  qed
  moreover have "(?c, Types.Grant, ?c) \<notin> state_asids_to_policy aag s"
    by (auto dest!: Arch.asids_auth)
  moreover have "(?c, Types.Grant, ?c) \<notin> state_irqs_to_policy aag s"
    by (auto dest!: Arch.irqs_auth)
  ultimately show ?thesis using assms(5) by (simp add: channels_def authority_def)
qed

section \<open>A state as described is on plan\<close>

lemma place_onto:
  assumes "length i = bits" "bits < 64"
  shows "\<exists>p < 2 ^ bits. i = place bits p"
proof (intro exI conjI)
  show "(of_bl i :: machine_word) < 2 ^ bits" using assms by (intro of_bl_length_less) simp_all
  show "i = place bits (of_bl i)" using assms by (simp add: place_def word_rep_drop)
qed

lemma described_slot:
  assumes "slots_as_described l place_of cn bits held s" "p < 2 ^ bits"
  shows "\<exists>c. caps_of_state s (cn, place bits p) = Some c \<and> (map_of held (unat p) = None \<longrightarrow> c = NullCap)
    \<and> (\<forall>h. map_of held (unat p) = Some h \<longrightarrow> is_cap l place_of h c)"
proof -
  from assms obtain c where "caps_of_state s (cn, place bits p) = Some c"
      "case map_of held (unat p) of None \<Rightarrow> c = NullCap | Some h \<Rightarrow> is_cap l place_of h c"
    unfolding slots_as_described_def by blast
  then show ?thesis by (cases "map_of held (unat p)") auto
qed

text \<open>What a domain that gets grants holds.\<close>

lemma described_channel:
  assumes held: "slots_as_described l place_of cn bits held s" "bits < 64" "\<forall>(_, h) \<in> set held. is_channel h"
    and c: "caps_of_state s (cn, i) = Some c"
  shows "c = NullCap \<or> (\<exists>n b R. c = EndpointCap (place_of (Endpoint_number n)) b R \<and> AllowGrant \<notin> R)
    \<or> (\<exists>n b R. c = NotificationCap (place_of (Notification_number n)) b R)"
proof -
  have "length i = bits" using held(1) c unfolding slots_as_described_def by blast
  then obtain p where p: "p < 2 ^ bits" "i = place bits p" using place_onto held(2) by blast
  from described_slot[OF held(1) p(1)] obtain c' where "caps_of_state s (cn, place bits p) = Some c'
      \<and> (map_of held (unat p) = None \<longrightarrow> c' = NullCap) \<and> (\<forall>h. map_of held (unat p) = Some h \<longrightarrow> is_cap l place_of h c')" ..
  note c' = this[THEN conjunct1] this[THEN conjunct2, THEN conjunct1, rule_format] this[THEN conjunct2, THEN conjunct2, rule_format]
  have same: "c' = c" using c c'(1) p(2) by simp
  show ?thesis
  proof (cases "map_of held (unat p)")
    case None
    then show ?thesis using c'(2) same by simp
  next
    case (Some h)
    have "is_channel h" using held(3) map_of_SomeD[OF Some] by auto
    moreover have grant: "AllowGrant \<in> right_of ` A \<longleftrightarrow> access.Grant \<in> A" for A
    proof -
      have "right_of a = AllowGrant \<longleftrightarrow> a = access.Grant" for a by (cases a) simp_all
      then show ?thesis unfolding image_iff by metis
    qed
    ultimately show ?thesis using c'(3)[OF Some] same by (cases h rule: is_channel.cases) (auto simp: grant)
  qed
qed

theorem described_start_on_plan:
  assumes fits: "layout_fits l plan" and s: "as_described aag U l place_of loader s"
    and kernel: "invs s" "Arch.no_grant s" "Arch.channels_apart aag s"
  shows "on_plan aag U (plan_of plan) (place_of Its_CNode) (monitor_bits l) (place_of The_Monitor) s"
proof -
  let ?cn = "place_of Its_CNode" and ?mt = "place_of The_Monitor" and ?bits = "monitor_bits l"
  let ?use = "plan_of plan" and ?C = "channels aag U s" and ?abs = "pasObjectAbs aag"
  have mt: "tcb_at ?mt s" "caps_of_state s (?mt, tcb_cnode_index 0) = Some (own_cspace ?cn ?bits)"
    and own: "slots_as_described l place_of ?cn ?bits (monitor_holds l) s"
    and nodes: "\<And>k. k < length (cnodes l) \<Longrightarrow> slots_as_described l place_of (place_of (CNode_number k))
        (size_bits (cnodes l ! k)) (holds (cnodes l ! k)) s"
    and parties: "parties_as_described aag U l place_of s"
    and loader: "loader \<noteq> ?cn" "\<not> tcb_at loader s" "?abs loader \<notin> U"
      "\<And>slot parent. cdt s slot = Some parent \<Longrightarrow> fst parent = loader"
    using s unfolding as_described_def derived_from_loader_def by blast+
  have trusted: "?abs ?mt \<notin> U" "?abs ?cn \<notin> U" "\<And>p. ep_at p s \<Longrightarrow> ?abs p \<notin> U"
      "\<And>t. tcb_at t s \<Longrightarrow> ?abs t = ?abs ?mt \<Longrightarrow> t = ?mt"
    and node_owner: "\<And>k. k < length (cnodes l) \<Longrightarrow> ?abs (place_of (CNode_number k)) = ?abs (place_of (Thread_of (owner (cnodes l ! k))))"
    and domain: "\<And>d. d < domains l \<Longrightarrow> ?abs (place_of (Thread_of d)) \<in> U"
      "\<And>d t. d < domains l \<Longrightarrow> tcb_at t s \<Longrightarrow> ?abs t = ?abs (place_of (Thread_of d)) \<Longrightarrow> t = place_of (Thread_of d)"
      "\<And>d q i c. d < domains l \<Longrightarrow> ?abs q = ?abs (place_of (Thread_of d)) \<Longrightarrow> \<not> tcb_at q s \<Longrightarrow> caps_of_state s (q, i) = Some c
        \<Longrightarrow> \<exists>k < length (cnodes l). owner (cnodes l ! k) = d \<and> q = place_of (CNode_number k)"
    using parties unfolding parties_as_described_def Let_def by blast+
  have bits: "0 < ?bits" "?bits < 64" "own_cnode < 2 ^ ?bits" using fits unfolding layout_fits_def by blast+
  have thread_slot: "own_thread < 2 ^ ?bits" using bits(3) unfolding own_thread_def own_cnode_def by (rule order.strict_trans[rotated]) simp
  have endpoint: "?abs ep \<in> ?C" if "caps_of_state s slot = Some (EndpointCap ep b R)" for slot ep b R
  proof -
    have "ep_at ep s" using caps_of_state_valid[OF kernel(1) that] by (simp add: valid_cap_simps)
    from endpoint_channel[OF kernel this trusted(3)[OF this]] show ?thesis .
  qed
  have small: "p < 2 ^ ?bits" if "unat p < 2 ^ ?bits" for p :: cptr
    using that bits(2) by (simp add: word_less_nat_alt)
  have used: "\<exists>c. p < 2 ^ ?bits \<and> caps_of_state s (?cn, place ?bits p) = Some c \<and> suits l (?use p) (map_of (monitor_holds l) (unat p))
      \<and> (map_of (monitor_holds l) (unat p) = None \<longrightarrow> c = NullCap)
      \<and> (\<forall>h. map_of (monitor_holds l) (unat p) = Some h \<longrightarrow> is_cap l place_of h c)" if "?use p \<noteq> Other" for p
  proof -
    note f = layout_fits_slot[OF fits that]
    from described_slot[OF own small[OF f(1)]] show ?thesis by (elim ex_forward) (simp add: small[OF f(1)] f(2))
  qed
  have node: "\<exists>k R. k < length (cnodes l) \<and> size_bits (cnodes l ! k) = unat depth \<and> 0 < unat depth \<and> unat depth < 64
      \<and> gets_grants l (owner (cnodes l ! k))
      \<and> caps_of_state s (?cn, place ?bits p) = Some (CNodeCap (place_of (CNode_number k)) (unat depth) [])"
    if "?use p = DomainCNode first depth" for p first depth
    using used[of p] that by (auto simp: suits_def split: option.splits prod.splits thing.splits)
  have channels: "c = NullCap \<or> (\<exists>ep b R. c = EndpointCap ep b R \<and> AllowGrant \<notin> R \<and> ?abs ep \<in> ?C) \<or> (\<exists>n b R. c = NotificationCap n b R)"
    if k: "k < length (cnodes l)" "gets_grants l (owner (cnodes l ! k))" "size_bits (cnodes l ! k) < 64"
      and c: "caps_of_state s (place_of (CNode_number k), i) = Some c" for k i c
  proof -
    have "\<forall>(_, h) \<in> set (holds (cnodes l ! k)). is_channel h"
      using k(1,2) nth_mem unfolding gets_grants_def by blast
    from described_channel[OF nodes[OF k(1)] k(3) this c] show ?thesis using c by (elim disjE exE conjE) (simp_all add: endpoint)
  qed
  have fit: "slot_fits aag U ?C ?cn ?bits s p (?use p)" if u: "?use p \<noteq> Other" for p
  proof -
    from used[OF u] obtain c where all: "p < 2 ^ ?bits \<and> caps_of_state s (?cn, place ?bits p) = Some c
        \<and> suits l (?use p) (map_of (monitor_holds l) (unat p)) \<and> (map_of (monitor_holds l) (unat p) = None \<longrightarrow> c = NullCap)
        \<and> (\<forall>h. map_of (monitor_holds l) (unat p) = Some h \<longrightarrow> is_cap l place_of h c)" ..
    have c: "p < 2 ^ ?bits" "caps_of_state s (?cn, place ?bits p) = Some c" "suits l (?use p) (map_of (monitor_holds l) (unat p))"
        "map_of (monitor_holds l) (unat p) = None \<Longrightarrow> c = NullCap"
        "\<And>h. map_of (monitor_holds l) (unat p) = Some h \<Longrightarrow> is_cap l place_of h c"
      using all by simp_all
    have "fits aag U ?C s (?use p) c"
    proof (cases "?use p")
      case (DomainCNode first depth)
      from node[OF this] obtain k where k: "k < length (cnodes l)" "size_bits (cnodes l ! k) = unat depth" "0 < unat depth"
          "unat depth < 64" "gets_grants l (owner (cnodes l ! k))" "c = CNodeCap (place_of (CNode_number k)) (unat depth) []"
        using c(2) by auto
      have "cte_wp_at channel_cap (place_of (CNode_number k), place (unat depth) i) s" for i
      proof -
        have "length (place (unat depth) i) = unat depth" using k(4) by (simp add: place_length)
        then obtain q where q: "q < 2 ^ unat depth" "place (unat depth) i = place (unat depth) q" using place_onto k(4) by blast
        obtain c' where c': "caps_of_state s (place_of (CNode_number k), place (unat depth) i) = Some c'"
          using described_slot[OF nodes[OF k(1), unfolded k(2)] q(1)] unfolding q(2) by blast
        from channels[OF k(1,5) _ c'] k(2,4) show ?thesis using c' by (auto simp: cte_wp_at_caps_of_state)
      qed
      then show ?thesis using k(3,4,6) unfolding DomainCNode by (simp add: word_less_nat_alt word_le_nat_alt)
    next
      case Thread
      then show ?thesis using c(3,5) domain(1) by (auto simp: suits_def split: option.splits prod.splits thing.splits)
    next
      case Endpoint
      then show ?thesis using c(2,3,5) endpoint by (auto simp: suits_def split: option.splits prod.splits thing.splits)
    next
      case Control
      then show ?thesis using c(2,3,5) endpoint
        by (auto simp: suits_def image_iff split: option.splits prod.splits thing.splits intro!: bexI[of _ access.Receive])
    next
      case Frame
      then obtain n R sz dev m where "c = ArchObjectCap (AARCH64_A.FrameCap (place_of (Page_number n)) R sz dev m)"
        using c(3,5) by (auto simp: suits_def split: option.splits prod.splits thing.splits)
      then show ?thesis unfolding Frame by (simp, blast)
    qed (use c(3-5) in \<open>auto simp: suits_def split: option.splits prod.splits thing.splits\<close>)
    then show ?thesis unfolding slot_fits_def using c(1,2) by blast
  qed
  have own_slots: "\<exists>t. caps_of_state s (?cn, place ?bits own_thread) = Some (ThreadCap t)"
      "caps_of_state s (?cn, place ?bits own_cnode) = Some (own_cspace ?cn ?bits)"
  proof -
    have "map_option fst (map_of (monitor_holds l) (unat own_thread)) = Some The_Monitor"
        "map_option fst (map_of (monitor_holds l) (unat own_cnode)) = Some Its_CNode"
      using fits unfolding layout_fits_def by blast+
    then obtain a b where held: "map_of (monitor_holds l) (unat own_thread) = Some (The_Monitor, a)"
        "map_of (monitor_holds l) (unat own_cnode) = Some (Its_CNode, b)"
      by (cases "map_of (monitor_holds l) (unat own_thread)"; cases "map_of (monitor_holds l) (unat own_cnode)") auto
    show "\<exists>t. caps_of_state s (?cn, place ?bits own_thread) = Some (ThreadCap t)"
      using described_slot[OF own thread_slot] by (elim exE) (simp add: held)
    show "caps_of_state s (?cn, place ?bits own_cnode) = Some (own_cspace ?cn ?bits)"
      using described_slot[OF own bits(3)] by (elim exE) (simp add: held)
  qed
  have planned: "slots_planned aag U ?C ?use ?cn ?bits ?mt s"
    unfolding slots_planned_def using bits trusted(2) mt(2) own_slots thread_slot fit by blast
  have grants: "?abs x \<in> U \<and> only_channels aag ?C (?abs x) s \<and> one_thread aag (?abs x) s"
    if x: "x \<in> domain_cnodes ?use ?cn ?bits s" for x
  proof -
    obtain p first depth where p: "?use p = DomainCNode first depth"
        "caps_of_state s (?cn, place ?bits p) = Some (CNodeCap x (unat depth) [])"
      using x unfolding domain_cnodes_def by blast
    from node[OF p(1)] p(2) obtain k where k: "k < length (cnodes l)" "gets_grants l (owner (cnodes l ! k))" "x = place_of (CNode_number k)"
      by auto
    let ?d = "owner (cnodes l ! k)"
    have d: "?d < domains l" using k(2) unfolding gets_grants_def by blast
    have who: "?abs x = ?abs (place_of (Thread_of ?d))" using node_owner[OF k(1)] k(3) by simp
    have "plain_cap aag ?C c" if q: "?abs q = ?abs x" "\<not> tcb_at q s" "caps_of_state s (q, i) = Some c" for q i c
    proof -
      from domain(3)[OF d q(1)[unfolded who] q(2,3)] obtain j where j: "j < length (cnodes l)" "owner (cnodes l ! j) = ?d"
          "q = place_of (CNode_number j)" by blast
      have "size_bits (cnodes l ! j) < 64" using fits nth_mem[OF j(1)] unfolding layout_fits_def by blast
      from channels[OF j(1) _ this q(3)[unfolded j(3)]] k(2) j(2) show ?thesis by auto
    qed
    then show ?thesis using domain(1,2)[OF d] who unfolding only_channels_def one_thread_def by metis
  qed
  have "apart (needed ?use ?cn ?bits) (taken aag U ?use ?cn ?bits s) (cdt s)"
    unfolding apart_def
  proof (intro ballI notI)
    fix y x assume y: "y \<in> needed ?use ?cn ?bits" and x: "x \<in> taken aag U ?use ?cn ?bits s" and path: "(x, y) \<in> (cdt_parent_rel (cdt s))\<^sup>*"
    from path show False
    proof (cases rule: converse_rtranclE)
      case base
      obtain p where p: "y = (?cn, place ?bits p)" "?use p \<in> {Endpoint, Notification, Control}" using y unfolding needed_def by blast
      have "\<not> tcb_at ?cn s" using cnode_not_thread[OF kernel(1) mt(2)[unfolded own_cspace_def]] .
      then obtain p' where p': "?use p' = Spare" "place ?bits p = place ?bits p'"
        using x trusted(2) unfolding base p(1) taken_def by auto
      have "p < 2 ^ ?bits" "p' < 2 ^ ?bits" using used[of p] used[of p'] p(2) p'(1) by auto
      from place_inj[OF this bits(2) p'(2)] show False using p(2) p'(1) by auto
    next
      case (step z)
      then have "fst x = loader" using loader(4) by (simp add: parent_step)
      then show False using x loader(1-3) unfolding taken_def by auto
    qed
  qed
  then show ?thesis
    unfolding on_plan_def one_thread_def using planned mt(1) trusted(1,4) grants[unfolded one_thread_def] by blast
qed

section \<open>The image that runs an agent\<close>

text \<open>
  So the plan holds from the start of that image on. The run may begin with \<open>start.c\<close>: the calls
  that it makes itself are on the list as well.
\<close>

corollary agent_start_on_plan:
  assumes "as_described aag U agent_layout place_of loader s"
    and "invs s" "Arch.no_grant s" "Arch.channels_apart aag s"
  shows "on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) s"
  using described_start_on_plan[OF agent_layout_fits assms] by (simp add: agent_layout_def)

theorem agent_image_keeps_plan:
  assumes "as_described aag U agent_layout place_of loader (snd (fst g))"
    and "Arch.no_grant (snd (fst g))" "Arch.channels_apart aag (snd (fst g))" "may_go_on aag U g"
    and run: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag (plan_of agent_plan) (place_of The_Monitor))\<^sup>*"
  shows "may_go_on aag U g'
    \<and> on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (snd (fst g'))"
proof (rule planned_run_keeps_plan[OF run assms(4)])
  have "may_run aag U (snd (fst g))" using assms(4) by (cases g; cases "fst g"; cases "snd g") auto
  then have "invs (snd (fst g))" by (simp add: may_run_def)
  then show "on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (snd (fst g))"
    by (rule agent_start_on_plan[OF assms(1) _ assms(2,3)])
  have "0 < domains agent_layout" by (simp add: agent_layout_def)
  then show "U \<noteq> {}" using assms(1) unfolding as_described_def parties_as_described_def Let_def by blast
qed

section \<open>The conditions can hold\<close>

text \<open>
  A state can be as described and meet the other conditions. \<open>agent_at_work\<close> has a smaller
  description than the agent's image, with one domain.
\<close>

definition example_layout :: layout where
  "example_layout = \<lparr>domains = 1, monitor_bits = 4, monitor_holds =
     [(0, Endpoint_number 0, [access.Receive]), (1, The_Monitor, []), (2, Its_CNode, []), (3, Thread_of 0, []),
      (4, CNode_number 0, []), (6, Endpoint_number 1, [access.Send, access.Grant_Reply]),
      (7, Notification_number 0, [access.Send]), (8, Page_number 0, [access.Receive]), (9, Space_of 0, [])],
     cnodes = [\<lparr>owner = 0, size_bits = 2, holds = [(0, Endpoint_number 0, [access.Send, access.Grant_Reply])]\<rparr>]\<rparr>"

definition example_plan :: "(nat \<times> slot_use) list" where
  "example_plan = [(0, Control), (3, Thread), (4, DomainCNode 1 2), (5, Spare),
     (6, Endpoint), (7, Notification), (8, Frame), (9, AddressSpace), (10, Unused)]"

lemma example_layout_fits: "layout_fits example_layout example_plan"
  by code_simp

context Arch begin

fun example_place :: "thing \<Rightarrow> obj_ref" where
  "example_place The_Monitor = monitor_thread"
| "example_place Its_CNode = monitor_cnode"
| "example_place (Thread_of _) = agent_thread"
| "example_place (CNode_number _) = agent_cnode"
| "example_place (Endpoint_number n) = (if n = 0 then endpoint else tool_endpoint)"
| "example_place (Notification_number _) = tool_notification"
| "example_place _ = tool_page"

lemma words_below:
  "p < 16 \<Longrightarrow> p \<in> {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 :: machine_word}" "p < 4 \<Longrightarrow> p \<in> {0, 1, 2, 3 :: machine_word}"
  by (simp_all add: word_less_nat_alt word_unat_eq_iff) arith+

lemma more_places:
  "place 4 11 = [True, False, True, True]" "place 4 12 = [True, True, False, False]"
  "place 4 13 = [True, True, False, True]" "place 4 14 = [True, True, True, False]"
  "place 4 15 = [True, True, True, True]"
  "place 2 0 = [False, False]" "place 2 1 = [False, True]" "place 2 2 = [True, False]" "place 2 3 = [True, True]"
  by (simp_all add: place_def to_bl_def bin_to_bl_def bin_to_bl_aux.simps)

theorem as_described_witness: "as_described example {Agent} example_layout example_place start_cnode agent_at_work"
proof -
  have length: "length i = n" if "caps_of_state agent_at_work (p, i) = Some c" "(p, n) \<in> {(monitor_cnode, 4), (agent_cnode, 2)}" for p i c n
    using that by (auto simp: tables_of_caps monitor_caps_def agent_caps_def empty_cnode_def split: if_split_asm)
  have monitor: "slots_as_described example_layout example_place monitor_cnode 4 (monitor_holds example_layout) agent_at_work"
    unfolding slots_as_described_def
  proof (intro conjI allI impI)
    fix p :: machine_word assume "p < 2 ^ 4"
    then have "p \<in> {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}" using words_below(1) by simp
    then show "\<exists>c. caps_of_state agent_at_work (monitor_cnode, place 4 p) = Some c
        \<and> (case map_of (monitor_holds example_layout) (unat p) of None \<Rightarrow> c = NullCap | Some h \<Rightarrow> is_cap example_layout example_place h c)"
      by (elim insertE emptyE; simp add: example_places more_places monitor_slots example_layout_def own_cspace_def monitor_table_def
            tool_page_cap_def root_cap_def)
         (simp_all add: tables_of_caps monitor_caps_def empty_cnode_def)
  qed (use length in blast)
  have agent: "slots_as_described example_layout example_place agent_cnode 2 (holds (cnodes example_layout ! 0)) agent_at_work"
    unfolding slots_as_described_def
  proof (intro conjI allI impI)
    fix p :: machine_word assume "p < 2 ^ 2"
    then have "p \<in> {0, 1, 2, 3}" using words_below(2) by simp
    then show "\<exists>c. caps_of_state agent_at_work (agent_cnode, place 2 p) = Some c
        \<and> (case map_of (holds (cnodes example_layout ! 0)) (unat p) of None \<Rightarrow> c = NullCap | Some h \<Rightarrow> is_cap example_layout example_place h c)"
      by (elim insertE emptyE; simp add: more_places example_layout_def tables_of_caps agent_caps_def empty_cnode_def insert_commute)
  qed (use length in blast)
  have endpoints: "belongs_to p \<noteq> Agent" if "ep_at p agent_at_work" for p
    using that agent_at_work_set_apart unfolding set_apart_def channels_apart_def by auto
  have agent_table: "q = agent_cnode"
    if q: "belongs_to q = Agent" "\<not> tcb_at q agent_at_work" "caps_of_state agent_at_work (q, i) = Some c" for q i c
  proof -
    obtain ko where "kheap agent_at_work q = Some ko"
      using q(3) by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases split: if_split_asm)
    then show ?thesis
    proof (cases rule: heap_cases)
      case old
      then show ?thesis using q(1) old_belongs by auto
    next
      case new
      then show ?thesis using q kinds(1) by (cases rule: objects_cases) (auto simp: other_caps)
    qed
  qed
  have parties: "parties_as_described example {Agent} example_layout example_place agent_at_work"
    unfolding parties_as_described_def Let_def
    using endpoints agent_table kinds(1) by (auto simp: example_layout_def dest: every_thread)
  have threads: "tcb_at monitor_thread agent_at_work" "\<not> tcb_at start_cnode agent_at_work"
    using kinds(2,6) by (auto simp: obj_at_def is_tcb is_cap_table)
  have loader: "derived_from_loader example {Agent} monitor_cnode start_cnode agent_at_work"
    unfolding derived_from_loader_def using threads(2) places_differ by auto
  have "caps_of_state agent_at_work (monitor_thread, tcb_cnode_index 0) = Some (own_cspace monitor_cnode 4)"
    by (simp add: has_caps own_cspace_def monitor_table_def)
  then show ?thesis unfolding as_described_def
    using monitor agent parties threads(1) loader by (simp add: example_layout_def)
qed

theorem described_start_witness:
  "layout_fits example_layout example_plan \<and> invs agent_at_work \<and> no_grant agent_at_work \<and> channels_apart example agent_at_work
   \<and> as_described example {Agent} example_layout example_place start_cnode agent_at_work"
  using example_layout_fits agent_at_work_invs agent_at_work_set_apart as_described_witness by (simp add: set_apart_def)

end

end

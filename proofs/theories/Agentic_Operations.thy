(*
 * Transitions of the capability monitor, mirroring
 * sandbox/model/agentic_model/monitor.py.
 *
 * monitor_step covers the six monitor operations; domain_step covers what
 * protection domains and tool servers can do with the capabilities they hold.
 * A request that the Python model refuses (Denied) is simply not a transition.
 *
 * Differences from the Python model:
 *   - A new capability takes any unused identifier, not the next one.
 *   - An operation is a single transition, so the suspend/resume bracket of the
 *     clean-up protocol is not visible and p_running never changes.
 *   - process and reply handle one message per transition. The Python methods
 *     repeat them until the list is empty.
 *   - The clean-up after several capabilities are lost is stated once for the
 *     whole set. The Python model reaches the same state one at a time.
 *   - As in the Python model, a copy is a child of the capability it was made
 *     from, for every kind of object. seL4 does this for badged endpoints, but
 *     makes every copy of a frame a child of the original, so the refinement
 *     proof (THM-11) has to treat buffers differently.
 *   - Data a tool has received, its response and the sanitiser's patterns are
 *     not modelled yet. They matter for I8, not for I2 to I6.
 *)

theory Agentic_Operations
  imports Agentic_Model
begin

section \<open>Protection domains\<close>

definition new_pd :: "pd_id \<Rightarrow> pd_state" where
  "new_pd d = \<lparr> p_name = d, p_taint = {}, p_running = True \<rparr>"

definition ensure_pd :: "pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "ensure_pd d s =
    (case m_pds s d of
       None \<Rightarrow> s\<lparr> m_pds := (m_pds s)(d \<mapsto> new_pd d) \<rparr>
     | Some _ \<Rightarrow> s)"

(* A domain the monitor has not met yet is untainted. *)
definition taint_of :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> label" where
  "taint_of s d = (case m_pds s d of None \<Rightarrow> {} | Some p \<Rightarrow> p_taint p)"

section \<open>Revocation and clean-up\<close>

definition holds_any :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> bool" where
  "holds_any caps d oid R \<equiv>
    \<exists>cid c. caps cid = Some c \<and> c_holder c = d \<and> c_obj c = oid \<and> c_rights c \<inter> R \<noteq> {}"

definition badge_live :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> right \<Rightarrow> bool" where
  "badge_live caps oid b r \<equiv>
    \<exists>cid c. caps cid = Some c \<and> c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> c_rights c"

(* Messages under badge b are dropped when b lost right r and no capability
   with that badge still has it. *)
definition drained :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> (cap \<times> right set) set \<Rightarrow> obj_id \<Rightarrow> right \<Rightarrow> badge \<Rightarrow> bool" where
  "drained caps lost oid r b \<equiv>
    (\<exists>(c, removed) \<in> lost. c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> removed) \<and>
    \<not> badge_live caps oid b r"

(* lost pairs each affected capability with the rights it lost; caps is the
   capability map after they were lost. *)
definition clean_obj ::
  "(cap_id \<rightharpoonup> cap) \<Rightarrow> (cap \<times> right set) set \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> obj_state" where
  "clean_obj caps lost oid ob =
    (case o_kind ob of
       Buffer \<Rightarrow>
         let losers = {c_holder c | c removed.
                         (c, removed) \<in> lost \<and> c_obj c = oid \<and> removed \<inter> {Read, Write} \<noteq> {}};
             mapped = o_mapped ob - {d \<in> losers. \<not> holds_any caps d oid {Read, Write}};
             ob' = ob\<lparr> o_mapped := mapped \<rparr>
         in if losers \<noteq> {} \<and> mapped \<subseteq> set_option (o_server ob)
            then ob'\<lparr> o_contents := '''', o_label := o_base ob \<rparr>
            else ob'
     | Store \<Rightarrow> ob
     | _ \<Rightarrow>
         ob\<lparr> o_queue := filter (\<lambda>(b, _). \<not> drained caps lost oid Write b) (o_queue ob),
             o_inflight := filter (\<lambda>(b, _). \<not> drained caps lost oid Call b) (o_inflight ob) \<rparr>)"

definition cleanup :: "(cap \<times> right set) set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cleanup lost s =
    s\<lparr> m_objects := (\<lambda>oid. map_option (clean_obj (m_caps s) lost oid) (m_objects s oid)) \<rparr>"

definition lost_caps :: "monitor_state \<Rightarrow> cap_id set \<Rightarrow> (cap \<times> right set) set" where
  "lost_caps s D = {(c, c_rights c) | c cid. cid \<in> D \<and> m_caps s cid = Some c}"

definition delete_caps :: "cap_id set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "delete_caps D s = cleanup (lost_caps s D) (s\<lparr> m_caps := m_caps s |` (- D) \<rparr>)"

definition subtree :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> cap_id set" where
  "subtree s cid = {x. descends s x cid}"

definition revoke_cap :: "cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "revoke_cap cid s = delete_caps (subtree s cid) s"

(* Descendants of cid go; cid itself stays with the smaller rights. *)
definition narrow_cap :: "cap_id \<Rightarrow> cap \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "narrow_cap cid c R s =
    (let D = subtree s cid - {cid} in
     cleanup (lost_caps s D \<union> {(c, c_rights c - R)})
       (s\<lparr> m_caps := (m_caps s |` (- D))(cid \<mapsto> c\<lparr> c_rights := R \<rparr>) \<rparr>))"

section \<open>Tainting\<close>

(* Capabilities of d that let it write to or call an object that does not
   admit taint T, with everything derived from them. *)
definition cut_off :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> label \<Rightarrow> cap_id set" where
  "cut_off s d T =
    {x. \<exists>root c ob. m_caps s root = Some c \<and> c_holder c = d \<and>
          c_rights c \<inter> {Write, Call} \<noteq> {} \<and>
          m_objects s (c_obj c) = Some ob \<and> \<not> admits ob T \<and>
          descends s x root}"

definition set_taint :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "set_taint d T s =
    s\<lparr> m_pds := (m_pds s)(d := map_option (\<lambda>p. p\<lparr> p_taint := T \<rparr>) (m_pds s d)) \<rparr>"

definition taint_pd :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "taint_pd d L s0 =
    (let s = ensure_pd d s0; T = taint_of s d \<union> L in
     if L \<subseteq> taint_of s d then s
     else delete_caps (cut_off s d T) (set_taint d T s))"

section \<open>Creating capabilities\<close>

definition add_cap :: "cap_id \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> cap_id
    \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "add_cap cid d oid R b parent s0 =
    (let s = ensure_pd d s0 in
     s\<lparr> m_caps := (m_caps s)(cid \<mapsto>
          \<lparr> c_id = cid, c_holder = d, c_obj = oid, c_rights = R,
            c_badge = b, c_parent = Some parent \<rparr>) \<rparr>)"

definition upd_obj :: "obj_id \<Rightarrow> (obj_state \<Rightarrow> obj_state) \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "upd_obj oid f s = s\<lparr> m_objects := (m_objects s)(oid := map_option f (m_objects s oid)) \<rparr>"

(* A domain that can read a buffer or store counts as having read it. *)
definition map_buffer :: "pd_id \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "map_buffer d oid ob R s =
    (if o_kind ob = Buffer \<and> R \<inter> {Read, Write} \<noteq> {}
     then upd_obj oid (\<lambda>ob. ob\<lparr> o_mapped := insert d (o_mapped ob) \<rparr>) s else s)"

definition taint_reader :: "pd_id \<Rightarrow> obj_state \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "taint_reader d ob R s = (if Read \<in> R then taint_pd d (o_label ob) s else s)"

definition fresh_badge :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> bool" where
  "fresh_badge s oid b \<equiv>
    b > 0 \<and> (\<forall>cid c. m_caps s cid = Some c \<and> c_obj c = oid \<longrightarrow> c_badge c \<noteq> Some b)"

(* d may be given rights R on ob without breaking I5. *)
definition flow_ok :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_state \<Rightarrow> right set \<Rightarrow> bool" where
  "flow_ok s d ob R \<equiv> R \<inter> {Write, Call} \<noteq> {} \<longrightarrow> admits ob (taint_of s d)"

section \<open>Monitor operations\<close>

inductive monitor_step :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  grant:
    "\<lbrakk> d \<noteq> monitor_pd; m_objects s oid = Some ob; o_kind ob \<in> {Buffer, Store};
       R \<noteq> {}; flow_ok s d ob R; m_originals s oid = Some orig; m_caps s cid = None \<rbrakk>
     \<Longrightarrow> monitor_step s
           (taint_reader d ob R (map_buffer d oid ob R (add_cap cid d oid R None orig s)))"
| mint:
    "\<lbrakk> d \<noteq> monitor_pd; m_objects s oid = Some ob; o_kind ob = Tool;
       R \<noteq> {}; fresh_badge s oid b; flow_ok s d ob R;
       m_originals s oid = Some orig; m_caps s cid = None \<rbrakk>
     \<Longrightarrow> monitor_step s (add_cap cid d oid R (Some b) orig s)"
| narrow:
    "\<lbrakk> m_caps s cid = Some c; c_holder c \<noteq> monitor_pd; R \<subseteq> c_rights c \<rbrakk>
     \<Longrightarrow> monitor_step s (narrow_cap cid c R s)"
| revoke:
    "\<lbrakk> m_caps s cid = Some c; c_holder c \<noteq> monitor_pd \<rbrakk>
     \<Longrightarrow> monitor_step s (revoke_cap cid s)"
| taint:
    "d \<noteq> monitor_pd \<Longrightarrow> monitor_step s (taint_pd d L s)"
| declassify:
    "\<lbrakk> d \<noteq> monitor_pd; m_objects s oid = Some ob; o_kind ob = Sanitiser;
       fresh_badge s oid b; m_originals s oid = Some orig; m_caps s cid = None \<rbrakk>
     \<Longrightarrow> monitor_step s (add_cap cid d oid {Call} (Some b) orig s)"

section \<open>Actions of protection domains and tool servers\<close>

(* d uses its capability cid, which carries right r, on object ob. *)
definition uses :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> cap_id \<Rightarrow> right \<Rightarrow> cap \<Rightarrow> obj_state \<Rightarrow> bool" where
  "uses s d cid r c ob \<equiv>
    d \<noteq> monitor_pd \<and> m_caps s cid = Some c \<and> c_holder c = d \<and>
    r \<in> c_rights c \<and> m_objects s (c_obj c) = Some ob"

inductive domain_step :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  start_pd:
    "domain_step s (ensure_pd d s)"
| read_obj:
    "\<lbrakk> uses s d cid Read c ob; o_kind ob \<in> {Buffer, Store} \<rbrakk>
     \<Longrightarrow> domain_step s (taint_pd d (o_label ob) s)"
| write_obj:
    "\<lbrakk> uses s d cid Write c ob; o_kind ob \<in> {Buffer, Store}; admits ob (taint_of s d) \<rbrakk>
     \<Longrightarrow> domain_step s (upd_obj (c_obj c)
           (\<lambda>ob. ob\<lparr> o_contents := data, o_label := o_label ob \<union> taint_of s d \<rparr>) s)"
| call_tool:
    "\<lbrakk> uses s d cid Call c ob; o_kind ob = Tool; admits ob (taint_of s d) \<rbrakk>
     \<Longrightarrow> domain_step s (taint_pd d (o_label ob) s)"
| call_held:
    "\<lbrakk> uses s d cid Call c ob; o_kind ob = Tool; admits ob (taint_of s d); c_badge c = Some b \<rbrakk>
     \<Longrightarrow> domain_step s (upd_obj (c_obj c)
           (\<lambda>ob. ob\<lparr> o_inflight := o_inflight ob @ [(b, d, data)] \<rparr>) s)"
| call_sanitiser:
    "\<lbrakk> uses s d cid Call c ob; o_kind ob = Sanitiser \<rbrakk> \<Longrightarrow> domain_step s s"
| send:
    "\<lbrakk> uses s d cid Write c ob; o_kind ob = Tool; admits ob (taint_of s d); c_badge c = Some b \<rbrakk>
     \<Longrightarrow> domain_step s (upd_obj (c_obj c)
           (\<lambda>ob. ob\<lparr> o_queue := o_queue ob @ [(b, d, data)] \<rparr>) s)"
| copy:
    "\<lbrakk> d \<noteq> monitor_pd; m_caps s cid = Some c; c_holder c = d;
       R \<noteq> {}; R \<subseteq> c_rights c; m_caps s cid' = None \<rbrakk>
     \<Longrightarrow> domain_step s (add_cap cid' d (c_obj c) R (c_badge c) cid s)"
| transfer:
    "\<lbrakk> d \<noteq> monitor_pd; m_caps s cid = Some c; c_holder c = d;
       uses s d via Grant v vob; o_kind vob = Tool; o_server vob = Some d';
       admits vob (taint_of s d); d' \<noteq> monitor_pd;
       m_objects s (c_obj c) = Some ob; flow_ok s d' ob (c_rights c);
       m_caps s cid' = None \<rbrakk>
     \<Longrightarrow> domain_step s
           (taint_reader d' ob (c_rights c) (map_buffer d' (c_obj c) ob (c_rights c)
             (add_cap cid' d' (c_obj c) (c_rights c) (c_badge c) cid s)))"
| process:
    "\<lbrakk> m_objects s oid = Some ob; o_queue ob = m # ms \<rbrakk>
     \<Longrightarrow> domain_step s (upd_obj oid (\<lambda>ob. ob\<lparr> o_queue := ms \<rparr>) s)"
| reply:
    "\<lbrakk> m_objects s oid = Some ob; o_inflight ob = (b, d, data) # ms \<rbrakk>
     \<Longrightarrow> domain_step s (taint_pd d (o_label ob) (upd_obj oid (\<lambda>ob. ob\<lparr> o_inflight := ms \<rparr>) s))"

section \<open>Executions\<close>

definition step :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "step s s' \<equiv> monitor_step s s' \<or> domain_step s s'"

(* The system as the static description sets it up: the monitor holds one
   original capability to each object, and nobody else holds anything. *)
definition initial :: "monitor_state \<Rightarrow> bool" where
  "initial s \<equiv>
    (\<forall>oid ob. m_objects s oid = Some ob \<longrightarrow>
      (\<exists>orig c. m_originals s oid = Some orig \<and> m_caps s orig = Some c \<and> c_obj c = oid) \<and>
      (o_kind ob = Sanitiser \<longrightarrow> o_clearance ob = None) \<and>
      (o_external ob \<and> o_kind ob \<noteq> Sanitiser \<longrightarrow> o_clearance ob \<noteq> None) \<and>
      o_label ob = o_base ob \<and> o_queue ob = [] \<and> o_inflight ob = [] \<and>
      o_mapped ob \<subseteq> set_option (o_server ob)) \<and>
    (\<forall>oid. m_originals s oid \<noteq> None \<longrightarrow> m_objects s oid \<noteq> None) \<and>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow>
      m_objects s (c_obj c) \<noteq> None \<and> m_originals s (c_obj c) = Some cid \<and>
      c_holder c = monitor_pd \<and> c_rights c = UNIV \<and> c_badge c = None \<and> c_parent c = None) \<and>
    (\<forall>d p. m_pds s d = Some p \<longrightarrow> p_taint p = {})"

inductive reachable :: "monitor_state \<Rightarrow> bool" where
  reachable_initial: "initial s \<Longrightarrow> reachable s"
| reachable_step: "\<lbrakk> reachable s; step s s' \<rbrakk> \<Longrightarrow> reachable s'"

end

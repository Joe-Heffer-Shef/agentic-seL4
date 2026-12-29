(*
 * What THM-09 still says when a tool server remembers what it was told to drop, and when a
 * sanitiser refuses a message because of the messages before it.
 *)

theory Agentic_Server_Code
  imports Agentic_Confidentiality Agentic_Authority
begin

section \<open>Servers with a memory, and sanitisers that count\<close>

text \<open>
  In \<open>ystep\<close> a tool server chooses its action from what it can read now. After a clean-up that no
  longer includes the messages that were dropped. A server that was taken over can say that it
  dropped them and keep them. Here a server chooses from everything that it could read at each of
  its turns so far, which includes every message that it ever saw.

  In \<open>ystep\<close> a sanitiser accepts a message by its filter alone. The one in
  sandbox/tools/sanitiser/ also refuses a client that has sent too many. Here a sanitiser may refuse
  a message for any reason that depends on the earlier messages with the same badge.
\<close>

type_synonym view = "obj_id \<Rightarrow> (string \<times> string list \<times> string \<times> message list \<times> message list) option"

datatype (plugins only: code) turn = TAsk sup_request | TGo pd_id | TServe obj_id "view list \<Rightarrow> srv_action"

text \<open>The messages that came with each badge, accepted or not, and what each tool's server could read.\<close>

record memory =
  sent :: "obj_id \<Rightarrow> badge \<Rightarrow> string list"
  saw :: "obj_id \<Rightarrow> view list"

definition no_notes :: memory where
  "no_notes \<equiv> \<lparr>sent = \<lambda>_ _. [], saw = \<lambda>_. []\<rparr>"

text \<open>The message that an action brings to a sanitiser.\<close>

definition brings :: "config \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> (obj_id \<times> badge \<times> string) option" where
  "brings g s p a \<equiv> case a of
     DCall k d _ \<Rightarrow> (case y_caps s p k of
       Some c \<Rightarrow> if Call \<in> k_rights c \<and> g_kind g (k_obj c) = Some Sanitiser
         then map_option (\<lambda>b. (k_obj c, b, d)) (k_badge c) else None
     | None \<Rightarrow> None)
   | _ \<Rightarrow> None"

text \<open>
  \<open>allow x ds d\<close> says whether the sanitiser \<open>x\<close> considers \<open>d\<close> after the messages \<open>ds\<close>. If not, the
  client is told that it was refused and nothing else happens. That is what using slot 0 does, which
  is always empty.
\<close>

type_synonym policy = "obj_id \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> bool"

definition limited :: "config \<Rightarrow> policy \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> dom_action" where
  "limited g allow n s p a \<equiv> case brings g s p a of
     Some (x, b, d) \<Rightarrow> if allow x (sent n x b) d then a else DRead 0
   | None \<Rightarrow> a"

abbreviation wants :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> dom_action" where
  "wants prog s p \<equiv> prog p (y_seen s p) (y_taint s p) (y_caps s p)"

text \<open>What happens in a turn, as an event of the flow system and the program that acts in it.\<close>

fun played :: "config \<Rightarrow> policy \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> sys_event" where
  "played g allow prog (TAsk r) n s = Ask r"
| "played g allow prog (TGo p) n s = Go p"
| "played g allow prog (TServe x server) n s =
     Serve x (\<lambda>_. server (saw n x @ [yobj_view g (g_label g x) s]))"

fun acting :: "config \<Rightarrow> policy \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> program" where
  "acting g allow prog (TGo p) n s = (\<lambda>_ _ _ _. limited g allow n s p (wants prog s p))"
| "acting g allow prog _ n s = (\<lambda>_ _ _ _. DIdle)"

fun noted :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn \<Rightarrow> sys \<Rightarrow> memory \<Rightarrow> memory" where
  "noted g prog (TAsk r) s n = n"
| "noted g prog (TGo p) s n = (case brings g s p (wants prog s p) of
     Some (x, b, d) \<Rightarrow> n\<lparr>sent := (sent n)(x := (sent n x)(b := sent n x b @ [d]))\<rparr>
   | None \<Rightarrow> n)"
| "noted g prog (TServe x server) s n = n\<lparr>saw := (saw n)(x := saw n x @ [yobj_view g (g_label g x) s])\<rparr>"

definition tstep :: "config \<Rightarrow> policy \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> sys" where
  "tstep g allow prog e n s \<equiv> ystep g (acting g allow prog e n s) (played g allow prog e n s) s"

fun trun :: "config \<Rightarrow> policy \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn list \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> sys" where
  "trun g allow prog [] n s = s"
| "trun g allow prog (e # es) n s = trun g allow prog es (noted g prog e s n) (tstep g allow prog e n s)"

fun treleases :: "config \<Rightarrow> policy \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> turn list \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow>
    (obj_id \<times> string) option list" where
  "treleases g allow L prog [] n s = []"
| "treleases g allow L prog (e # es) n s =
     visible g L (release g (acting g allow prog e n s) (played g allow prog e n s) s) #
     treleases g allow L prog es (noted g prog e s n) (tstep g allow prog e n s)"

text \<open>A refused message goes nowhere: the client is told, and nothing else changes.\<close>

lemma refused_message:
  assumes "sys_ok g s" "brings g s p (wants prog s p) = Some (x, b, d)" "\<not> allow x (sent n x b) d"
  shows "tstep g allow prog (TGo p) n s = tell {p} Refused s"
proof -
  have "y_caps s p 0 = None" using sys_ok_cap(2)[OF assms(1), of p 0] by (cases "y_caps s p 0") auto
  moreover have "leave g s (tell {p} Refused s) = tell {p} Refused s"
    by (rule leave_idle) (simp add: assms(1), simp add: tell_def)
  ultimately show ?thesis using assms(2,3) by (simp add: tstep_def dom_step_def limited_def)
qed

section \<open>A badge has one holder\<close>

text \<open>
  On seL4 no domain can copy a capability, and each badge is issued once. So all messages with one
  badge come from one domain.
\<close>

definition one_holder :: "sys \<Rightarrow> bool" where
  "one_holder s \<equiv> \<forall>p k c q j c' b. y_caps s p k = Some c \<and> y_caps s q j = Some c' \<and>
     k_obj c = k_obj c' \<and> k_badge c = Some b \<and> k_badge c' = Some b \<longrightarrow> p = q"

definition badges_noted :: "sys \<Rightarrow> bool" where
  "badges_noted s \<equiv> \<forall>p k c b. y_caps s p k = Some c \<and> k_badge c = Some b \<longrightarrow> b \<in> y_badges s (k_obj c)"

text \<open>Each capability with a badge was there before, or is the one that this request issues.\<close>

definition issued_by :: "sup_request \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> bool" where
  "issued_by r s t \<equiv> (\<forall>x. y_badges s x \<subseteq> y_badges t x) \<and> (\<forall>p k c b. y_caps t p k = Some c \<and> k_badge c = Some b \<longrightarrow>
     (\<exists>c'. y_caps s p k = Some c' \<and> k_obj c' = k_obj c \<and> k_badge c' = Some b) \<or>
     (b \<notin> y_badges s (k_obj c) \<and> b \<in> y_badges t (k_obj c) \<and>
       ((\<exists>R. r = SMint p (k_obj c) R b) \<or> r = SDeclassify p (k_obj c) b)))"

lemma issued_same: "issued_by r s s"
  by (simp add: issued_by_def)

lemma issued_shrinks:
  assumes t: "issued_by r s t" and less: "shrinks t u" and badges: "y_badges u = y_badges t"
  shows "issued_by r s u"
  unfolding issued_by_def badges
proof (rule conjI)
  show "\<forall>x. y_badges s x \<subseteq> y_badges t x" using t unfolding issued_by_def by blast
  show "\<forall>p k c b. y_caps u p k = Some c \<and> k_badge c = Some b \<longrightarrow>
     (\<exists>c'. y_caps s p k = Some c' \<and> k_obj c' = k_obj c \<and> k_badge c' = Some b) \<or>
     (b \<notin> y_badges s (k_obj c) \<and> b \<in> y_badges t (k_obj c) \<and>
       ((\<exists>R. r = SMint p (k_obj c) R b) \<or> r = SDeclassify p (k_obj c) b))"
  proof (intro allI impI, elim conjE)
    fix p k c b assume c: "y_caps u p k = Some c" "k_badge c = Some b"
    obtain d where d: "y_caps t p k = Some d" "kfewer d c" by (rule shrinksE[OF less c(1)])
    then have e: "k_obj c = k_obj d" "k_badge d = Some b" using c(2) by (simp_all add: kfewer_def)
    show "(\<exists>c'. y_caps s p k = Some c' \<and> k_obj c' = k_obj c \<and> k_badge c' = Some b) \<or>
     (b \<notin> y_badges s (k_obj c) \<and> b \<in> y_badges t (k_obj c) \<and>
       ((\<exists>R. r = SMint p (k_obj c) R b) \<or> r = SDeclassify p (k_obj c) b))"
      unfolding e(1) using t d(1) e(2) unfolding issued_by_def by blast
  qed
qed

lemma issued_add:
  assumes "issued_by r s t" "k_badge c = None"
  shows "issued_by r s (add_kcap p c t)"
  using assms unfolding issued_by_def by (auto simp: add_kcap_def split: if_splits)

lemma issued_new:
  assumes "b \<notin> y_badges s x" "k_obj c = x" "k_badge c = Some b" "(\<exists>R. r = SMint p x R b) \<or> r = SDeclassify p x b"
  shows "issued_by r s (add_kcap p c (use_kbadge x b s))"
  using assms unfolding issued_by_def by (auto simp: add_kcap_def use_kbadge_def split: if_splits)

lemma issued_badge: "issued_by r s (use_kbadge x b s)"
  unfolding issued_by_def by (auto simp: use_kbadge_def)

lemma issued_sup:
  assumes ok: "sys_ok g s"
  shows "issued_by r s (sup_step g r s)"
proof -
  have settled: "issued_by r s (settle g u t) = issued_by r s t" for u t by (simp add: issued_by_def)
  have raise: "issued_by r s (raise g p l t)" if "issued_by r s t" for p l t
    using that issued_shrinks[OF that raised_shrinks] by (simp add: raise_raised settled)
  have "issued_by r s (sup_raw g r s)"
  proof (cases r)
    case (SGrant p x R)
    have t: "issued_by r s (take_back g x p s)" by (rule issued_shrinks[OF issued_same take_back_shrinks]) simp
    have "issued_by r s (issue_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr> u)"
      if "issued_by r s u" for u
      using issued_add[OF that] raise unfolding issue_kcap_def by simp
    then show ?thesis unfolding SGrant sup_raw.simps Let_def using t issued_same unfolding SGrant by simp
  next
    case (SMint p x R b)
    have "issued_by r s (mint_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr> (use_kbadge x b s))"
      if "b \<notin> y_badges s x"
      using issued_new[OF that, of _ r p] raise unfolding mint_kcap_def SMint by simp
    then show ?thesis unfolding SMint sup_raw.simps using issued_same issued_badge unfolding SMint by simp
  next
    case (SDeclassify p x b)
    then show ?thesis using issued_same issued_badge issued_new[of b s x _ r p] by simp
  next
    case (SNarrow k R)
    have "shrinks s (drop_below k (set_kcap k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))"
      if "kcap_at s k = Some c" for c
      using that by (auto simp: shrinks_def kfewer_def drop_below_def set_kcap_def kcap_at_def split: option.splits if_splits)
    then have "issued_by r s (drop_below k (set_kcap k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))"
      if "kcap_at s k = Some c" for c
      by (rule issued_shrinks[OF issued_same]) (simp_all add: that drop_below_def set_kcap_def)
    then show ?thesis using issued_same settled unfolding SNarrow by (auto split: option.split)
  next
    case (SRevoke k)
    have "shrinks s (drop_below k (set_kcap k None s))"
      by (auto simp: shrinks_def kfewer_def drop_below_def set_kcap_def split: option.splits if_splits)
    then have "issued_by r s (drop_below k (set_kcap k None s))"
      by (rule issued_shrinks[OF issued_same]) (simp add: drop_below_def set_kcap_def)
    then show ?thesis using issued_same settled unfolding SRevoke by (auto split: option.split)
  next
    case (STaint p l)
    then show ?thesis using raise[OF issued_same] by simp
  qed
  then show ?thesis unfolding sup_step_def leave_def settled by (rule issued_shrinks[OF _ strip_shrinks]) simp
qed

lemma one_holder_sup:
  assumes "sys_ok g s" "one_holder s" "badges_noted s"
  shows "one_holder (sup_step g r s)" "badges_noted (sup_step g r s)"
proof -
  note i = issued_sup[OF assms(1), of r, unfolded issued_by_def]
  have grow: "y_badges s x \<subseteq> y_badges (sup_step g r s) x" for x using i by blast
  have from_s: "(\<exists>c'. y_caps s p k = Some c' \<and> k_obj c' = k_obj c \<and> k_badge c' = Some b) \<or>
     (b \<notin> y_badges s (k_obj c) \<and> b \<in> y_badges (sup_step g r s) (k_obj c) \<and>
       ((\<exists>R. r = SMint p (k_obj c) R b) \<or> r = SDeclassify p (k_obj c) b))"
    if "y_caps (sup_step g r s) p k = Some c" "k_badge c = Some b" for p k c b
    using i that by blast
  show "badges_noted (sup_step g r s)"
    unfolding badges_noted_def
  proof (intro allI impI, elim conjE)
    fix p k c b assume "y_caps (sup_step g r s) p k = Some c" "k_badge c = Some b"
    from from_s[OF this] show "b \<in> y_badges (sup_step g r s) (k_obj c)"
      using assms(3) grow unfolding badges_noted_def by (metis subsetD)
  qed
  show "one_holder (sup_step g r s)"
    unfolding one_holder_def
  proof (intro allI impI, elim conjE)
    fix p k c q j c' b
    assume c: "y_caps (sup_step g r s) p k = Some c" "k_badge c = Some b"
      and c': "y_caps (sup_step g r s) q j = Some c'" "k_badge c' = Some b" and x: "k_obj c = k_obj c'"
    from from_s[OF c] from_s[OF c'] show "p = q"
    proof (elim disjE exE conjE)
      fix d d' assume "y_caps s p k = Some d" "k_obj d = k_obj c" "k_badge d = Some b"
        "y_caps s q j = Some d'" "k_obj d' = k_obj c'" "k_badge d' = Some b"
      then show ?thesis using assms(2) x unfolding one_holder_def by metis
    qed (use assms(3) x in \<open>unfold badges_noted_def, (metis sup_request.inject(2,3) sup_request.distinct)+\<close>)
  qed
qed

section \<open>What is the same in both runs\<close>

text \<open>
  Two systems and their memory. The observer sees the same, and what is noted about the badges and
  tools within \<open>L\<close> is the same.
\<close>

definition alike :: "config \<Rightarrow> label \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> bool" where
  "alike g L n s m t \<equiv> ylow g L s t \<and> (\<forall>x. g_label g x \<subseteq> L \<longrightarrow> saw n x = saw m x) \<and>
     (\<forall>p k c b. y_taint s p \<subseteq> L \<and> y_caps s p k = Some c \<and> k_badge c = Some b \<longrightarrow>
        sent n (k_obj c) b = sent m (k_obj c) b)"

text \<open>What each system meets on its own, from boot on.\<close>

definition sound :: "config \<Rightarrow> memory \<Rightarrow> sys \<Rightarrow> bool" where
  "sound g n s \<equiv> sys_ok g s \<and> plain g s \<and> one_holder s \<and> badges_noted s \<and>
     (\<forall>x b. sent n x b \<noteq> [] \<longrightarrow> b \<in> y_badges s x)"

lemma sound_boot: "sound g no_notes (yboot d r)"
  by (simp add: sound_def sys_ok_boot plain_boot no_notes_def)
     (simp add: one_holder_def badges_noted_def yboot_def)

lemma never_copies_acting:
  assumes "never_copies prog"
  shows "never_copies (acting g allow prog e n s)"
  using assms by (cases e) (auto simp: never_copies_def limited_def split: option.splits if_splits)

lemma turn_auth:
  assumes "plain g s" "never_copies prog" "\<And>r. e \<noteq> TAsk r"
  shows "same_auth (tstep g allow prog e n s) s"
  unfolding tstep_def
  by (rule ystep_auth[OF assms(1) never_copies_acting[OF assms(2)]]) (use assms(3) in \<open>cases e; simp\<close>)

lemma brings_some:
  assumes "brings g s p a = Some (x, b, d)"
  obtains k c where "y_caps s p k = Some c" "k_obj c = x" "k_badge c = Some b"
  using assms by (auto simp: brings_def split: dom_action.splits option.splits if_splits)

lemma sound_step:
  assumes s: "sound g n s" and tight: "tight_config g" and prog: "never_copies prog"
    and e: "\<And>r. e = TAsk r \<Longrightarrow> plain_request r"
  shows "sound g (noted g prog e s n) (tstep g allow prog e n s)"
proof -
  let ?t = "tstep g allow prog e n s"
  have ok: "sys_ok g s" "plain g s" "one_holder s" "badges_noted s" and used: "\<And>x b. sent n x b \<noteq> [] \<Longrightarrow> b \<in> y_badges s x"
    using s unfolding sound_def by blast+
  have "open_sanitisers g" using tight by (simp add: tight_config_def)
  then have t: "sys_ok g ?t" unfolding tstep_def by (rule sys_ok_step[OF _ ok(1)])
  have p: "plain g ?t" unfolding tstep_def
    by (rule plain_step[OF ok(2) never_copies_acting[OF prog]]) (use e in \<open>cases e; simp\<close>)
  show ?thesis
  proof (cases "\<exists>r. e = TAsk r")
    case True
    then obtain r where r: "e = TAsk r" by blast
    have eq: "?t = sup_step g r s" by (simp add: r tstep_def)
    have "\<And>x. y_badges s x \<subseteq> y_badges ?t x" using issued_sup[OF ok(1), of r] unfolding eq issued_by_def by blast
    then have "sent n x b \<noteq> [] \<Longrightarrow> b \<in> y_badges ?t x" for x b using used by blast
    moreover have "one_holder ?t" "badges_noted ?t" unfolding eq by (rule one_holder_sup[OF ok(1,3,4)])+
    ultimately show ?thesis using t p unfolding sound_def r by simp
  next
    case False
    then have auth: "same_auth ?t s" using turn_auth[OF ok(2) prog] by blast
    then have same: "y_caps ?t = y_caps s" "y_badges ?t = y_badges s" by (simp_all add: same_auth_def)
    have "b \<in> y_badges s x" if "sent (noted g prog e s n) x b \<noteq> []" for x b
    proof (cases e)
      case (TGo q)
      then show ?thesis using that used ok(4)
        by (auto simp: badges_noted_def split: option.splits if_splits elim!: brings_some)
    qed (use that used False in auto)
    then show ?thesis using t p ok(3,4) unfolding sound_def one_holder_def badges_noted_def same by blast
  qed
qed

lemma own_brings:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "brings g t p a = brings g s p a" "wants prog t p = wants prog s p"
  using ylow_dom[OF assms] by (simp_all add: brings_def cong: dom_action.case_cong)

lemma alike_low:
  assumes "alike g L n s m t" "y_taint s p \<subseteq> L"
  shows "limited g allow m t p (wants prog t p) = limited g allow n s p (wants prog s p)"
proof -
  have low: "ylow g L s t" using assms(1) unfolding alike_def by blast
  have "sent m x b = sent n x b" if "brings g s p a = Some (x, b, d)" for a x b d
    using that assms unfolding alike_def by (metis brings_some)
  then show ?thesis unfolding limited_def own_brings[OF low assms(2)] by (simp split: option.split)
qed

text \<open>A step of a domain above \<open>L\<close>. It may do something else in each system.\<close>

lemma high_differs:
  assumes low: "ylow g L s t" and tight: "tight_config g" and ok: "sys_ok g s" "sys_ok g t"
    and callers: "callers_ok g L s" and high: "\<not> y_taint s p \<subseteq> L"
    and same: "visible g L (release g prog (Go p) s) = visible g L (release g prog' (Go p) t)"
  shows "ylow g L (ystep g prog (Go p) s) (ystep g prog' (Go p) t)"
proof -
  have t_high: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF low] high by blast
  note t_callers = callers_ylow[OF callers low]
  show ?thesis
  proof (cases "visible g L (release g prog (Go p) s)")
    case None
    then have "ylow g L s (ystep g prog (Go p) s)" "ylow g L t (ystep g prog' (Go p) t)"
      using same high_silent[OF ok(1) callers tight high] high_silent[OF ok(2) t_callers tight t_high] by auto
    then show ?thesis using low by (blast intro: ylow_sym ylow_trans)
  next
    case (Some r)
    obtain snk d where r: "r = (snk, d)" by (cases r)
    have "ylow g L (put snk d s) (ystep g prog (Go p) s)" "ylow g L (put snk d t) (ystep g prog' (Go p) t)"
      using Some r same high_release[OF ok(1) high] high_release[OF ok(2) t_high] by auto
    then show ?thesis using ylow_put[OF low, of snk d] by (blast intro: ylow_sym ylow_trans)
  qed
qed

lemma high_serves_differ:
  assumes low: "ylow g L s t" and tight: "tight_config g" and ok: "sys_ok g s" "sys_ok g t"
    and callers: "callers_ok g L s" and x: "\<not> g_label g x \<subseteq> L"
  shows "ylow g L (ystep g prog (Serve x f) s) (ystep g prog (Serve x f') t)"
  using high_serve[OF ok(1) callers tight x] high_serve[OF ok(2) callers_ylow[OF callers low] tight x] low
  by (blast intro: ylow_sym ylow_trans)

lemma step_low:
  assumes like: "alike g L n s m t" and s: "sound g n s" and t: "sound g m t" and tight: "tight_config g"
    and same: "visible g L (release g (acting g allow prog e n s) (played g allow prog e n s) s) =
      visible g L (release g (acting g allow prog e m t) (played g allow prog e m t) t)"
  shows "ylow g L (tstep g allow prog e n s) (tstep g allow prog e m t)"
proof -
  have low: "ylow g L s t" using like unfolding alike_def by blast
  have ok: "sys_ok g s" "sys_ok g t" "callers_ok g L s" using s t unfolding sound_def plain_def by blast+
  show ?thesis
  proof (cases e)
    case (TAsk r)
    then show ?thesis unfolding tstep_def by (simp del: ystep.simps) (rule ystep_consistent[OF low ok tight], simp add: release_def)
  next
    case (TGo p)
    show ?thesis
    proof (cases "y_taint s p \<subseteq> L")
      case True
      have a: "acting g allow prog (TGo p) m t = acting g allow prog (TGo p) n s" by (simp add: alike_low[OF like True])
      show ?thesis unfolding tstep_def TGo a played.simps using same unfolding TGo a played.simps by (rule ystep_consistent[OF low ok tight])
    next
      case False
      show ?thesis unfolding tstep_def using same unfolding TGo played.simps by (rule high_differs[OF low tight ok False])
    qed
  next
    case (TServe x f)
    show ?thesis
    proof (cases "g_label g x \<subseteq> L")
      case True
      have "played g allow prog e m t = played g allow prog e n s" "acting g allow prog e m t = acting g allow prog e n s"
        using like True view_within[OF low True] unfolding alike_def by (simp_all add: TServe)
      then show ?thesis unfolding tstep_def by (simp del: ystep.simps) (rule ystep_consistent[OF low ok tight], simp add: TServe release_def)
    next
      case False
      show ?thesis unfolding tstep_def TServe played.simps acting.simps by (rule high_serves_differ[OF low tight ok False])
    qed
  qed
qed

lemma sup_taint_grows: "y_taint s p \<subseteq> y_taint (sup_step g r s) p"
proof -
  have "y_taint s p \<subseteq> y_taint (raise g q l u) p" if "y_taint u = y_taint s" for q l u
    using raise_grows[of u p g q l] by (simp add: that)
  then have "y_taint s p \<subseteq> y_taint (sup_raw g r s) p"
    by (cases r) (auto simp: Let_def issue_kcap_def mint_kcap_def drop_below_def set_kcap_def split: option.split)
  then show ?thesis by (simp add: sup_step_def leave_def)
qed

lemma noted_other:
  assumes "one_holder s" "y_caps s p k = Some c" "k_badge c = Some b" "p \<noteq> q"
  shows "sent (noted g prog (TGo q) s n) (k_obj c) b = sent n (k_obj c) b"
proof (cases "brings g s q (wants prog s q)")
  case (Some m)
  obtain x b' d where m: "m = (x, b', d)" by (cases m)
  obtain j c' where "y_caps s q j = Some c'" "k_obj c' = x" "k_badge c' = Some b'" by (rule brings_some[OF Some[unfolded m]])
  then have "\<not> (k_obj c = x \<and> b = b')" using assms unfolding one_holder_def by metis
  then show ?thesis by (auto simp: Some m)
qed simp

lemma alike_step:
  assumes like: "alike g L n s m t" and s: "sound g n s" and t: "sound g m t"
    and prog: "never_copies prog"
    and low': "ylow g L (tstep g allow prog e n s) (tstep g allow prog e m t)"
  shows "alike g L (noted g prog e s n) (tstep g allow prog e n s) (noted g prog e t m) (tstep g allow prog e m t)"
proof -
  let ?s = "tstep g allow prog e n s"
  have low: "ylow g L s t" and saw: "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> saw n x = saw m x"
    and sent: "\<And>p k c b. y_taint s p \<subseteq> L \<Longrightarrow> y_caps s p k = Some c \<Longrightarrow> k_badge c = Some b \<Longrightarrow>
      sent n (k_obj c) b = sent m (k_obj c) b"
    using like unfolding alike_def by blast+
  have holder: "one_holder s" "one_holder t" and plain: "plain g s" and ok: "sys_ok g s"
    and used: "\<And>x b. sent n x b \<noteq> [] \<Longrightarrow> b \<in> y_badges s x" "\<And>x b. sent m x b \<noteq> [] \<Longrightarrow> b \<in> y_badges t x"
    using s t unfolding sound_def by blast+
  have "saw (noted g prog e s n) x = saw (noted g prog e t m) x" if x: "g_label g x \<subseteq> L" for x
    using saw[OF x] view_within[OF low x] by (cases e) (auto split: option.split)
  moreover have "sent (noted g prog e s n) (k_obj c) b = sent (noted g prog e t m) (k_obj c) b"
    if p: "y_taint ?s p \<subseteq> L" and c: "y_caps ?s p k = Some c" "k_badge c = Some b" for p k c b
  proof (cases "\<exists>r. e = TAsk r")
    case True
    then obtain r where r: "e = TAsk r" by blast
    have eq: "?s = sup_step g r s" by (simp add: r tstep_def)
    have p': "y_taint s p \<subseteq> L" using sup_taint_grows[of s p g r] p unfolding eq by blast
    have badges: "y_badges t = y_badges s" using low by (simp add: ylow_def)
    have "(\<exists>c'. y_caps s p k = Some c' \<and> k_obj c' = k_obj c \<and> k_badge c' = Some b) \<or> b \<notin> y_badges s (k_obj c)"
      using issued_sup[OF ok, of r] c unfolding eq issued_by_def by blast
    then have "sent n (k_obj c) b = sent m (k_obj c) b" using sent[OF p'] used unfolding badges by metis
    then show ?thesis by (simp add: r)
  next
    case False
    then have "same_auth ?s s" using turn_auth[OF plain prog] by blast
    then have p': "y_taint s p \<subseteq> L" and c': "y_caps s p k = Some c" using p c(1) by (simp_all add: same_auth_def)
    note same = sent[OF p' c' c(2)]
    show ?thesis
    proof (cases e)
      case (TGo q)
      show ?thesis
      proof (cases "q = p")
        case True
        have "brings g t p (wants prog t p) = brings g s p (wants prog s p)" using own_brings[OF low p'] by metis
        then show ?thesis using same by (auto simp: TGo True split: option.split)
      next
        case False
        have "y_caps t p k = Some c" using ylow_dom(2)[OF low p'] c' by simp
        then show ?thesis unfolding TGo noted_other[OF holder(1) c' c(2) False[symmetric]]
          using noted_other[OF holder(2) _ c(2) False[symmetric]] same by metis
      qed
    qed (use False same in auto)
  qed
  ultimately show ?thesis using low' unfolding alike_def by blast
qed

text \<open>
  THM-09 for such servers and sanitisers. No agent copies a capability, which none can on seL4, and
  no request gives out the right to pass one on.
\<close>

theorem confidentiality_with_memory:
  assumes "tight_config g" "never_copies prog" "\<And>r. TAsk r \<in> set es \<Longrightarrow> plain_request r"
    and "sound g n s" "sound g m t" "alike g L n s m t"
    and "treleases g allow L prog es n s = treleases g allow L prog es m t"
  shows "ylow g L (trun g allow prog es n s) (trun g allow prog es m t)"
  using assms(3-)
proof (induction es arbitrary: n s m t)
  case Nil
  then show ?case by (simp add: alike_def)
next
  case (Cons e es)
  have r: "e = TAsk r \<Longrightarrow> plain_request r" for r using Cons.prems(1) by simp
  have rel: "visible g L (release g (acting g allow prog e n s) (played g allow prog e n s) s) =
      visible g L (release g (acting g allow prog e m t) (played g allow prog e m t) t)"
    "treleases g allow L prog es (noted g prog e s n) (tstep g allow prog e n s) =
      treleases g allow L prog es (noted g prog e t m) (tstep g allow prog e m t)"
    using Cons.prems(5) by simp_all
  note low = step_low[OF Cons.prems(4,2,3) assms(1) rel(1)]
  show ?case unfolding trun.simps
    by (rule Cons.IH[OF Cons.prems(1) sound_step[OF Cons.prems(2) assms(1,2) r] sound_step[OF Cons.prems(3) assms(1,2) r]
          alike_step[OF Cons.prems(4,2,3) assms(2) low] rel(2)]) simp_all
qed

text \<open>From boot: what an external service receives depends on the secrets only through what was released.\<close>

corollary external_service_with_memory:
  assumes "tight_config g" "never_copies prog" "\<And>r. TAsk r \<in> set es \<Longrightarrow> plain_request r"
    and "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x \<and> r x = r' x" "g_label g snk \<subseteq> L"
    and "treleases g allow L prog es no_notes (yboot d r) = treleases g allow L prog es no_notes (yboot d' r')"
  shows "y_recv (trun g allow prog es no_notes (yboot d r)) snk = y_recv (trun g allow prog es no_notes (yboot d' r')) snk"
proof -
  have "ylow g L (yboot d r) (yboot d' r')" by (rule ylow_boot) (rule assms(4))
  then have "alike g L no_notes (yboot d r) no_notes (yboot d' r')" by (simp add: alike_def)
  from ylow_objD[OF confidentiality_with_memory[OF assms(1-3) sound_boot sound_boot this assms(6)], of snk] assms(5)
  show ?thesis by (simp add: yobj_view_def)
qed

section \<open>This is about more runs, and not other ones\<close>

text \<open>A sanitiser that refuses nothing and servers without a memory give the runs of THM-09.\<close>

fun forgetful :: "sys_event \<Rightarrow> turn" where
  "forgetful (Ask r) = TAsk r"
| "forgetful (Go p) = TGo p"
| "forgetful (Serve x server) = TServe x (\<lambda>vs. server (last vs))"

lemma forgetful_step: "tstep g (\<lambda>_ _ _. True) prog (forgetful e) n s = ystep g prog e s"
  by (cases e) (simp_all add: tstep_def limited_def split: option.split)

theorem without_memory: "trun g (\<lambda>_ _ _. True) prog (map forgetful es) n s = yrun g prog es s"
  by (induction es arbitrary: n s) (simp_all add: yrun_def forgetful_step)

text \<open>What a server has seen it can keep, whatever it is told to drop and whatever it answers.\<close>

lemma never_forgets:
  assumes "(b, p, d) \<in> set (y_queue s x) \<or> (b, p, d) \<in> set (y_calls s x)"
  shows "\<exists>v \<in> set (saw (noted g prog (TServe x server) s n) x). \<exists>mem recv resp q cs.
      v x = Some (mem, recv, resp, q, cs) \<and> (b, p, d) \<in> set q \<union> set cs"
  using assms by (auto simp: yobj_view_def)

lemma keeps_what_it_saw: "set (saw n x) \<subseteq> set (saw (noted g prog e s n) x)"
  by (cases e) (auto split: option.split)

section \<open>Non-vacuity witness\<close>

text \<open>
  The agent of THM-09's witness tries to report twice. The sanitiser takes one message for each
  badge. The secrets differ, one report arrives, and the agent is told that the other was refused.
\<close>

definition once :: policy where
  "once x ds d \<equiv> ds = []"

definition x_turns :: "turn list" where
  "x_turns \<equiv> map forgetful x_before @ [TGo ''agent'', TGo ''agent'']"

lemma x_quiet:
  assumes "brings x_config s p (wants x_agent s p) = None"
  shows "tstep x_config once x_agent (TGo p) n s = ystep x_config x_agent (Go p) s"
    "noted x_config x_agent (TGo p) s n = n"
    "release x_config (acting x_config once x_agent (TGo p) n s) (Go p) s = release x_config x_agent (Go p) s"
  using assms by (simp_all add: tstep_def limited_def release_def)

lemma x_asks:
  "tstep x_config once x_agent (TAsk r) n s = ystep x_config x_agent (Ask r) s"
  "release x_config (acting x_config once x_agent (TAsk r) n s) (Ask r) s = None"
  by (simp_all add: tstep_def release_def)

abbreviation "x_first \<equiv> no_notes\<lparr>sent := (\<lambda>_ _. [])(''san'' := (\<lambda>_. [])(9 := [''report'']))\<rparr>"

lemma x_none:
  "brings x_config (x_state v {} x_caps1 2 [] [] {7} {}) ''agent'' (wants x_agent (x_state v {} x_caps1 2 [] [] {7} {}) ''agent'') = None"
  "brings x_config (x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}) ''agent''
    (wants x_agent (x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}) ''agent'') = None"
  "brings x_config (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}) ''agent''
    (wants x_agent (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}) ''agent'') = None"
  by (simp_all add: brings_def x_step_defs)

lemma x_report:
  "tstep x_config once x_agent (TGo ''agent'') no_notes (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']] [''hello'', ''report''] {7} {9}"
  "noted x_config x_agent (TGo ''agent'') (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) no_notes = x_first"
  "release x_config (acting x_config once x_agent (TGo ''agent'') no_notes (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}))
    (Go ''agent'') (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) = Some (''net'', ''report'')"
  by (simp_all add: tstep_def limited_def brings_def once_def no_notes_def release_def x_step_defs fun_eq_iff)

lemma x_again:
  "tstep x_config once x_agent (TGo ''agent'') x_first (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']] [''hello'', ''report''] {7} {9}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered''], Refused] [''hello'', ''report''] {7} {9}"
  "release x_config (acting x_config once x_agent (TGo ''agent'') x_first (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']] [''hello'', ''report''] {7} {9}))
    (Go ''agent'') (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']] [''hello'', ''report''] {7} {9}) = None"
  by (simp_all add: tstep_def limited_def brings_def once_def no_notes_def release_def x_step_defs fun_eq_iff)

lemma x_ends:
  "trun x_config once x_agent x_turns no_notes (yboot (x_data v) (\<lambda>_. '''')) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered''], Refused] [''hello'', ''report''] {7} {9}"
  "treleases x_config once {} x_agent x_turns no_notes (yboot (x_data v) (\<lambda>_. '''')) =
    [None, None, None, None, None, None, Some (''net'', ''report''), None]"
proof -
  note steps = x_turns_def x_before_def list.map append.simps forgetful.simps trun.simps treleases.simps played.simps
    x_asks noted.simps(1) x0 x1 x2 x3 x4 x5 x6 x_quiet[OF x_none(1)] x_quiet[OF x_none(2)] x_quiet[OF x_none(3)] x_report x_again
  show "trun x_config once x_agent x_turns no_notes (yboot (x_data v) (\<lambda>_. '''')) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered''], Refused] [''hello'', ''report''] {7} {9}"
    by (simp only: steps)
  show "treleases x_config once {} x_agent x_turns no_notes (yboot (x_data v) (\<lambda>_. '''')) =
    [None, None, None, None, None, None, Some (''net'', ''report''), None]"
    by (simp only: steps) (simp add: release_def visible_def x_step_defs)
qed

lemma confidentiality_with_memory_nonvacuous:
  fixes s t
  defines "s \<equiv> yboot (x_data ''0'') (\<lambda>_. '''')" and "t \<equiv> yboot (x_data ''1'') (\<lambda>_. '''')"
  shows "tight_config x_config \<and> never_copies x_agent \<and> (\<forall>r. TAsk r \<in> set x_turns \<longrightarrow> plain_request r)"
    and "sound x_config no_notes s \<and> sound x_config no_notes t \<and> alike x_config {} no_notes s no_notes t \<and> s \<noteq> t"
    and "treleases x_config once {} x_agent x_turns no_notes s = treleases x_config once {} x_agent x_turns no_notes t"
    and "y_recv (trun x_config once x_agent x_turns no_notes s) ''net'' = [''hello'', ''report'']"
    and "y_seen (trun x_config once x_agent x_turns no_notes s) ''agent'' =
      [Data [''''], Data [''0''], Refused, Data [''delivered''], Refused]"
proof -
  show "tight_config x_config \<and> never_copies x_agent \<and> (\<forall>r. TAsk r \<in> set x_turns \<longrightarrow> plain_request r)"
    using x_tight by (auto simp: never_copies_def x_agent_def x_turns_def x_before_def plain_request_def split: if_splits)
  have "ylow x_config {} s t"
    unfolding s_def t_def by (rule ylow_boot) (simp add: x_config_def x_data_def split: if_splits)
  moreover have "y_mem s ''vault'' \<noteq> y_mem t ''vault''" by (simp add: s_def t_def yboot_def x_data_def)
  ultimately show "sound x_config no_notes s \<and> sound x_config no_notes t \<and> alike x_config {} no_notes s no_notes t \<and> s \<noteq> t"
    using sound_boot by (auto simp: s_def t_def alike_def)
  show "treleases x_config once {} x_agent x_turns no_notes s = treleases x_config once {} x_agent x_turns no_notes t"
    unfolding s_def t_def x_ends ..
  show "y_recv (trun x_config once x_agent x_turns no_notes s) ''net'' = [''hello'', ''report'']"
    "y_seen (trun x_config once x_agent x_turns no_notes s) ''agent'' =
      [Data [''''], Data [''0''], Refused, Data [''delivered''], Refused]"
    unfolding s_def x_ends by (simp_all add: x_state_def)
qed

end

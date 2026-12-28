(*  Run on HOL in the image, while it is built: each case is a way to a false theorem, or to
    a circular assignment, in Isabelle2025-2 without soundness.patch. Prints one line for
    each case, and SOUND only if all of them are closed off.

    The first three cases follow the report by Kevin Kappelmann and Fabian Huch to the
    isabelle-users mailing list, 27 October 2026.
*)

local

val ctxt = Proof_Context.init_global (Thy_Info.get_theory "Main");
val read = Syntax.read_prop ctxt;
val trueI = Global_Theory.get_thm (Proof_Context.theory_of ctxt) "HOL.TrueI";

fun prove prop tac = Goal.prove ctxt [] [] prop (K tac) |> Drule.export_without_context;
val auto = auto_tac ctxt;

(*A rule that keeps a flex-flex pair, because it is composed from two that leave x and P open*)
val keep = prove (read "x True ==> x True") (assume_tac ctxt 1);
val all_rule = prove (read "P True ==> ALL x::bool. P True") auto;
val not_all_rule = prove (read "P True ==> (ALL x::bool. ~ P True) ==> False") auto;

(*A rule whose premise and conclusion each start with a quantifier and an implication. The
  conclusion's bound variable has the name of the unknown w, so renaming it renames w too*)
val split_rule =
  let
    val premise = Thm.cterm_of ctxt (read "!!z::bool. z = w ==> z ~= w");
    val v = Thm.cterm_of ctxt (Free ("v", HOLogic.boolT));
    val false_rule =
      Goal.prove ctxt [] [] (Logic.list_implies ([Thm.term_of premise, read "True"], read "False")) (K auto);
  in
    (*made with rules of the kernel, because tactics would move the quantifier to the front*)
    Thm.implies_elim false_rule (Thm.assume premise)
    |> Thm.forall_intr_name ("w", v) |> Thm.implies_intr premise
    |> Thm.generalize (Names.empty, Names.make1_set "w") 1
  end;
val split_aux = prove (read "z = True ==> z ~= False") auto;

(*Is there a way through these tactics that leaves no goal?*)
fun proves prop tacs =
  Goal.init (Thm.cterm_of ctxt prop)
  |> EVERY tacs
  |> Seq.filter (fn st => Thm.nprems_of st = 0)
  |> Seq.pull |> is_some;

fun resolves rule = resolve_tac ctxt [rule] 1;

val resolution =
  proves (read "ALL y::bool. False") [resolves (keep RS all_rule), resolves trueI];

val elimination =
  proves (read "ALL y::bool. ~ False ==> False")
    [eresolve_tac ctxt [rotate_prems 1 (keep RS not_all_rule)] 1, resolves trueI];

(*The variable G makes the unifier match the rule's conclusion as a whole, quantifier included*)
val premise =
  let
    val body = Var (("G", 0), (HOLogic.boolT --> HOLogic.boolT) --> propT) $
      Abs ("v", HOLogic.boolT, Bound 0);
  in proves body [resolves split_rule, resolves split_aux, assume_tac ctxt 1] end;

(*  ?v f = c (f (q (?z (?v f)))) under a binder f. Copying the right side into ?v goes through
    a new variable, which the release assigns a term with ?v in it before it assigns ?v. The
    kernel comes to hounifiers from unifiers, for terms outside Miller's pattern fragment.  *)
val circular =
  let
    val T = HOLogic.natT;
    val F = T --> T;
    val v = Var (("v", 0), F --> T) $ Bound 0;
    val right = Free ("c", F) $ (Bound 0 $ (Free ("q", F) $ (Var (("z", 0), F) $ v)));
    fun reaches env seen t =
      exists (fn (xi, U) =>
        member (op =) seen xi orelse
          (case Envir.lookup env (xi, U) of
            NONE => false
          | SOME u => reaches env (xi :: seen) u)) (Term.add_vars t []);
    val results =
      Unify.hounifiers [] (Context.Proof ctxt, Envir.empty 0, [(Abs ("f", F, v), Abs ("f", F, right))])
      |> Seq.chop 5 |> #1;
  in
    if null results then error "the unifier found no result, so this case tests nothing"
    else exists (fn (env, _) => reaches env [] v) results
  end;

val cases =
 [("resolution renames only part of a rule", resolution),
  ("elimination renames only part of a rule", elimination),
  ("a premise is renamed only in part", premise),
  ("the unifier makes a circular assignment", circular)];

in

val _ = List.app (fn (name, bad) =>
  writeln ((if bad then "UNSOUND: " else "closed off: ") ^ name)) cases;
val _ = if exists #2 cases then () else writeln "SOUND";

end;

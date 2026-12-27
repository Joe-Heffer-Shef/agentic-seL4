(*  Appended to src/Pure/unify.ML by the Dockerfile beside this file.

    Isabelle2025-2's higher-order unifier can give an ill-typed result, from which False can
    be proved with no axiom, sorry or oracle (arXiv 2612.26284). The kernel does not check
    the result, and neither can anything built on it. This checks every one that the kernel
    uses: the Dockerfile makes src/Pure/thm.ML call Kernel_Unify instead of Unify.

    Other code may call Unify on terms that have no type of their own, such as the body of
    a quantifier, and AutoCorres2 does. The kernel certifies whatever is built from those.

    An ill-typed result ends the process, because a proof method could catch an exception.
*)

structure Kernel_Unify =
struct

exception ILL_TYPED of string;

(*The type of a term under the type assignment of env, where every application has to fit*)
fun strict_type env =
  let
    val norm = Envir.norm_type (Envir.type_env env);
    fun typ Ts (Abs (_, T, body)) = let val T' = norm T in T' --> typ (T' :: Ts) body end
      | typ Ts (t $ u) =
          (case typ Ts t of
            Type ("fun", [T, U]) =>
              if T = typ Ts u then U else raise ILL_TYPED "an argument does not fit its function"
          | _ => raise ILL_TYPED "an application of something that is not a function")
      | typ Ts (Bound i) =
          (nth Ts i handle General.Subscript => raise ILL_TYPED "a loose bound variable")
      | typ _ (Const (_, T)) = norm T
      | typ _ (Free (_, T)) = norm T
      | typ _ (Var (_, T)) = norm T;
  in (norm, typ []) end;

fun check (env, tpairs) =
  let
    val (norm, typ) = strict_type env;
    fun check_assignment (_, (T, t)) () =
      if norm T = typ t then () else raise ILL_TYPED "a variable and its value differ in type";
    fun check_pair (t, u) =
      if typ t = typ u then () else raise ILL_TYPED "a pair that is left differs in type";
  in Vartab.fold check_assignment (Envir.term_env env) (); List.app check_pair tpairs end;

fun checked result =
  (check result; result) handle ILL_TYPED msg =>
    (TextIO.output (TextIO.stdErr, "typed unifier: ILL-TYPED RESULT: " ^ msg ^ "\n");
     TextIO.flushOut TextIO.stdErr;
     OS.Process.terminate OS.Process.failure);

fun unifiers params = Seq.map checked (Unify.unifiers params);

fun smash_unifiers context tus env =
  Seq.map (fn env' => #1 (checked (env', []))) (Unify.smash_unifiers context tus env);

end;

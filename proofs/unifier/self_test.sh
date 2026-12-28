#!/usr/bin/env bash
#
# Run in the image, while it is built.
#
#   types      The type check has to accept a well-typed result and stop the process for an
#              ill-typed one. The faulty result is made by hand, and goes through
#              Kernel_Unify.unifiers as it comes, because there is nothing left to unify.
#   soundness  The ways to a false theorem in soundness_test.ML have to be closed off.

set -euo pipefail

isabelle=/home/isabelle/Isabelle/bin/isabelle

if [ "${1:-}" = soundness ]; then
    dir="$(mktemp -d)"
    cp "$(dirname "${BASH_SOURCE[0]}")/soundness_test.ML" "$dir"
    echo 'theory Soundness_Test imports Main begin ML_file "soundness_test.ML" end' >"$dir/Soundness_Test.thy"
    log="$("$isabelle" process_theories -l HOL -O -D "$dir" Soundness_Test 2>&1)" || true
    grep -E '^(UNSOUND|closed off): ' <<<"$log" || true
    if ! grep -qx SOUND <<<"$log" || grep -q '^UNSOUND' <<<"$log"; then
        printf 'error: the soundness fixes do not work\n%s\n' "$log" >&2
        exit 1
    fi
    exit 0
fi
[ "${1:-}" = types ] || { echo "usage: self_test.sh types|soundness" >&2; exit 2; }

# Usage: result TYPE. Assigns a term of type prop to a variable of this type.
result() {
    "$isabelle" ML_process -l Pure -e "
        val env = Envir.update ((((\"x\", 0), $1)), Free (\"a\", propT)) (Envir.empty 0);
        val _ = Seq.pull (Kernel_Unify.unifiers (Context.Theory (Thy_Info.get_theory \"Pure\"), env, []));
        val _ = Seq.pull (Kernel_Unify.smash_unifiers (Context.Theory (Thy_Info.get_theory \"Pure\")) [] env);
        val _ = writeln \"ACCEPTED\";" 2>&1 || true
}

good="$(result propT)"
bad="$(result '(propT --> propT)')"
if ! grep -q '^ACCEPTED' <<<"$good" || grep -q ACCEPTED <<<"$bad" || ! grep -q 'ILL-TYPED RESULT' <<<"$bad"; then
    printf 'error: the type check does not work\n%s\n%s\n' "$good" "$bad" >&2
    exit 1
fi
echo "typed unifier: the check tells a well-typed result from an ill-typed one"

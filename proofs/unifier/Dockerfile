# Isabelle2025-2 with later soundness fixes to its kernel (soundness.patch), and a kernel that
# checks the types of its unifier's results (typed_unify.ML). HOL is rebuilt with both.
# scripts/isabelle.sh typed-unifier checks the proofs in this image.
FROM makarius/isabelle:Isabelle2025-2

USER root
RUN apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends patch \
    && rm -rf /var/lib/apt/lists/*

COPY soundness.patch soundness_test.ML typed_unify.ML self_test.sh /tmp/unifier/
# --fuzz=0: the fixes have to fit exactly, whatever a new release brings.
RUN cd /home/isabelle/Isabelle && patch -p1 --fuzz=0 < /tmp/unifier/soundness.patch
# All four calls in the kernel have to be changed, whatever a new release brings.
RUN cd /home/isabelle/Isabelle/src/Pure \
    && cat /tmp/unifier/typed_unify.ML >> unify.ML \
    && sed -i -E 's/\bUnify\.(smash_)?unifiers\b/Kernel_&/' thm.ML \
    && [ "$(grep -c 'Kernel_Unify\.' thm.ML)" = 4 ] \
    && ! grep -E '(^|[^_])Unify\.' thm.ML
USER isabelle

RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps Pure \
    && bash /tmp/unifier/self_test.sh types
RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps HOL \
    && bash /tmp/unifier/self_test.sh soundness

# Isabelle2025-2 with a kernel that checks the types of its unifier's results
# (typed_unify.ML), and HOL rebuilt with it. scripts/isabelle.sh typed-unifier checks the proofs in this image.
FROM makarius/isabelle:Isabelle2025-2

COPY typed_unify.ML self_test.sh /tmp/unifier/
USER root
# All four calls in the kernel have to be changed, whatever a new release brings.
RUN cd /home/isabelle/Isabelle/src/Pure \
    && cat /tmp/unifier/typed_unify.ML >> unify.ML \
    && sed -i -E 's/\bUnify\.(smash_)?unifiers\b/Kernel_&/' thm.ML \
    && [ "$(grep -c 'Kernel_Unify\.' thm.ML)" = 4 ] \
    && ! grep -E '(^|[^_])Unify\.' thm.ML
USER isabelle

RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps Pure \
    && bash /tmp/unifier/self_test.sh
RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps HOL

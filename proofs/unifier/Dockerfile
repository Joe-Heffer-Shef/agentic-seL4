# Isabelle2025-2 with a unifier that checks the types of its results (typed_unify.ML), and
# HOL rebuilt with it. scripts/isabelle.sh typed-unifier checks the proofs in this image.
FROM makarius/isabelle:Isabelle2025-2

COPY typed_unify.ML self_test.sh /tmp/unifier/
USER root
RUN cat /tmp/unifier/typed_unify.ML >> /home/isabelle/Isabelle/src/Pure/unify.ML
USER isabelle

RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps Pure \
    && bash /tmp/unifier/self_test.sh
RUN /home/isabelle/Isabelle/bin/isabelle build -b -o system_heaps HOL

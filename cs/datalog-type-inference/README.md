# Type inference for Datalog

A review of

> Max Schäfer and Oege de Moor. Type Inference for Datalog with Complex Type
> Hierarchies. POPL 2010, pages 145–156.

and a repair of its containment check for type programs.

- [popl10-review.pdf](popl10-review.pdf): the review, which looks for errors
  in the proofs. Its main finding is that the completeness theorem for
  containment of type programs (Theorem 16) fails as stated: the consensus of
  Definition 7, as printed, keeps the inhabitation constraints of both
  operands, including those that the merged column already witnesses.
- [popl10-addendum.pdf](popl10-addendum.pdf): the repaired containment check.
  It gives the algorithm, proves it sound and complete, works the paper's
  examples through it, and determines the cost of the algorithm and the
  complexity of the containment problem.
- `popl10-review.tex` and `popl10-addendum.tex`: the LaTeX sources. To rebuild
  a PDF, run `pdflatex` twice on its source. Both use standard packages only;
  a full TeX Live has all of them.
- [reference-implementation](reference-implementation): a Python model of the
  paper's definitions and of the repaired algorithm, with the scripts behind
  the counterexamples and checks that the two documents quote.

The review and the addendum were written by Claude (Anthropic) in December
2026. As in Sections 3–5 of the paper, containment is relative to the type
hierarchy and not to the schema. The mechanical checks cover very small type
algebras only: they support the proofs in the addendum and do not replace
them.

# Type inference for Datalog

A review of

> Max Schäfer and Oege de Moor. Type Inference for Datalog with Complex Type
> Hierarchies. POPL 2010, pages 145–156.

a repair of its containment check for type programs, and an extension of the
repaired check to universal type formulas.

- [popl10-review.pdf](popl10-review.pdf): the review, which looks for errors
  in the proofs. Its main finding is that the completeness theorem for
  containment of type programs (Theorem 16) fails as stated: the consensus of
  Definition 7, as printed, keeps the inhabitation constraints of both
  operands, including those that the merged column already witnesses.
- [popl10-addendum.pdf](popl10-addendum.pdf): the repaired containment check.
  It gives the algorithm, proves it sound and complete, works the paper's
  examples through it, and determines the cost of the algorithm and the
  complexity of the containment problem.
- [popl10-addendum-2.pdf](popl10-addendum-2.pdf): the second addendum. It
  extends the repaired check with emptiness constraints, that is, with the
  formula ∀y.t(y), which says that every individual satisfies the type
  proposition t. This covers universal quantification over a variable that is
  only tested for its type, and negation of type programs without equality.
  The containment check stays complete with one more consensus form, and the
  complexity classes of the first addendum are unchanged for emptiness
  constraints. The extension also brings the schema into the containment
  check, which closes the gap described in Section 5 of the review. Its
  Section 8 makes the type hierarchy part of the type programs: a hierarchy
  is itself an emptiness constraint, so it can be a hypothesis on the
  left-hand side of a containment instead of a parameter of the theory, and
  the typing of a program modulo a hierarchy is its typing without one, cut
  down to the hierarchy.
- `popl10-review.tex`, `popl10-addendum.tex` and `popl10-addendum-2.tex`: the
  LaTeX sources. To rebuild a PDF, run `pdflatex` twice on its source. All
  three use standard packages only; a full TeX Live has all of them.
- [reference-implementation](reference-implementation): a Python model of the
  paper's definitions, of the repaired algorithm and of its extension, with
  the scripts behind the counterexamples and checks that the three documents
  quote.

The review and the two addenda were written by Claude (Anthropic) in December
2026. In the first addendum, as in Sections 3–5 of the paper, containment is
relative to the type hierarchy and not to the schema; the second addendum
reduces containment relative to the schema to that case, and then treats the
hierarchy as a hypothesis of the same kind. The mechanical
checks cover very small type algebras only: they support the proofs in the
addenda and do not replace them.

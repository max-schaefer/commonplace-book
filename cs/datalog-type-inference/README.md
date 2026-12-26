# Type inference for Datalog

A review of

> Max Schäfer and Oege de Moor. Type Inference for Datalog with Complex Type
> Hierarchies. POPL 2010, pages 145–156.

a repair of its containment check for type programs, an extension of the
repaired check to universal type formulas, a calculus of lower types, which
bound a program from below, and a layered account of the resulting type
system.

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
- [popl10-addendum-3.pdf](popl10-addendum-3.pdf): the third addendum, on
  lower types. The paper bounds a program from above by a type program, so it
  has to give most negations the type ⊤. By the paper's schema every column of
  an extensional relation is exactly its type, and this also bounds programs
  from below. The addendum gives a calculus that computes, for a program and
  a set of its variables, a type program that is contained in the projection
  of the program to these variables, and that types a negation by the negated
  lower type of its body. Both types carry an index, which holds the variables
  that the program is projected to and the equalities that the calculus has
  solved, so the program is never rewritten. The addendum proves the calculus
  sound. The calculus is exact
  for programs that use their extensionals one column at a time, and for a
  join along a foreign key that the hierarchy knows, which makes such joins
  removable. It is not optimal in general: best lower types are not
  determined by those of the parts. For negation-free programs they are
  computable without recursion and not computable with it. The rule for
  joins is optional and is the expensive part of the calculus: with it, the
  time is exponential in the number of atoms of a join.
- [popl10-layers.pdf](popl10-layers.pdf): a layered account of the type
  system of the paper and the addenda. It adds one feature at a time, from
  atoms that are used one column at a time, through conjunctive queries,
  disjunction, equality, recursion and negation, to hypotheses such as the
  hierarchy. For each layer it gives the rules that the calculus gains, the
  soundness statement with its proof, and whether the upper and the lower
  type are still best types, with the reason where they are not. The layers
  up to conjunctive queries are new in their detail. On a query that is a
  tree of atoms below a visible variable, both types have closed forms that
  differ in one quantifier, and the lower type is best if the tree never
  leaves an atom through a column and enters the next atom of the same
  extensional through that column. Where it does, two atoms can share a
  tuple, and the calculus misses the best lower type unless the query is
  folded first. The later layers put
  the statements of the paper and the addenda in this order and add some:
  the lower type of a disjunction of such tree queries is best if the
  disjuncts enter differently at the root, the negation of such a tree query
  is typed best on both sides, and a hypothesis that contains the foreign
  keys of a tree query makes the query equivalent to the type of its root.
  Conjunctive queries are complete: in a thin database, where every element
  stands in one tuple for each of its columns, atoms that share a variable in
  a column share their tuple, and folding the query accordingly gives its
  best lower type in polynomial time. If a cycle survives the folding, the
  query must hold nowhere. For a tree without a visible variable
  the disjunction over all roots is best, which an earlier version left open.
  The databases that refute a query are infinite at first and are wound up
  into finite ones, so the results hold for finite databases as well.
  For a disjunction of such tree queries the best lower type is its frame
  type: the disjuncts are laid over one tree of witnesses, and under every
  choice of atoms for the witnesses one of them must be true. The calculus
  returns it once the disjuncts are joined over common witnesses; merging
  them two at a time is not enough, and deciding where a disjunction must
  hold is coNP-complete.
- `popl10-review.tex`, `popl10-addendum.tex`, `popl10-addendum-2.tex`,
  `popl10-addendum-3.tex` and `popl10-layers.tex`: the LaTeX sources. To
  rebuild a PDF, run `pdflatex` twice on its source. All five use standard
  packages only; a full TeX Live has all of them.
- [reference-implementation](reference-implementation): a Python model of the
  paper's definitions, of the repaired algorithm, of its extension and of the
  lower types, with the scripts behind the counterexamples and checks that the
  five documents quote.

The review, the three addenda and the layered account were written by Claude
(Anthropic) in December 2026. In the first addendum, as in Sections 3–5 of the
paper, containment is relative to the type hierarchy and not to the schema;
the second addendum reduces containment relative to the schema to that case,
and then treats the hierarchy as a hypothesis of the same kind. The third
addendum and the layered account are about type inference, so they work with
the schema throughout. The mechanical checks cover very small type algebras
and small random databases only: they support the proofs in these documents
and do not replace them.

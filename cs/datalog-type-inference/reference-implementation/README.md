# Reference implementation

A small Python model of Sections 3–5 of the paper, of the repaired saturation
algorithm of the addendum, of its extension with emptiness constraints in the
second addendum and of the lower types of the third addendum, with the scripts
that produced the counterexamples and checks quoted in the review, the three
addenda and the layered account `popl10-layers.pdf`. Below, "the addendum" is
the first one, `popl10-addendum.pdf`.

It needs Python 3 and nothing beyond the standard library.

Type propositions are stored as sets of atoms, an atom being a truth
assignment to the type symbols that satisfies the hierarchy. Semantic
entailment between typings is decided exactly, by enumerating the atom of each
variable, the equality pattern among the variables, and the set of inhabited
atoms. This limits the model to very small type algebras and arities. That is
enough for counterexamples and exhaustive checks, and not meant for real
programs. The module for the third addendum is about Datalog programs with
extensionals of any arity, so it also evaluates programs and types in concrete
databases, which it generates at random so that every column of an extensional
is exactly its type.

## Modules

| File | Contents |
| --- | --- |
| `ttc.py` | The type algebra, TTCs, normalisation, the order and meet. The consensus of Definition 7 under the two readings discussed in the review, the repaired consensus of the addendum (Definition 3), and saturation as in Algorithms 1 and 2 of the paper. Exact semantic entailment. |
| `repaired.py` | Reduce, Discharge, Consensus and Saturate, that is, Algorithms 1 and 2 of the addendum, and the weight of Definition 4. Also a less pruned variant that the checks use for comparison. |
| `typing_ops.py` | `inst`, `forget`, meet and join on typings: the operations that Algorithm 3 of the addendum is built from. |
| `paper_algorithms.py` | Algorithms 3 and 4 of the paper as printed, with switches for the corrections discussed in the review. |
| `enumeration.py` | All TTCs and all abstract models over a small type algebra. |
| `randgen.py` | Random TTCs and typings, seeded. |
| `pretty.py` | Pretty-printer. |
| `bounded.py` | TTCs with a bound, as in the second addendum: normalisation, the order and meet, the three consensus forms of Definition 2, Reduce, Discharge, Consensus and Saturate (Algorithm 1), the weight of Definition 3, and exact semantics by enumeration of abstract models. |
| `bounded_typing_ops.py` | `inst`, `forget`, projection, meet and join on bounded typings, the typing of an emptiness atom, and the complement of a typing. |
| `type_programs.py` | Type programs with emptiness atoms and negation, as nested tuples. The typing algorithm of Section 4 of the second addendum, that is, Algorithm 3 of the addendum with its two new cases, and the direct evaluation of a program in a concrete interpretation. |
| `bounded_randgen.py` | Random bounded TTCs. |
| `two_sided.py` | The calculus of the third addendum (Definitions 2 to 4): the upper and the lower type of a Datalog program for a set of visible variables, as type formulas with universal quantifiers and simultaneous definitions. Both types are computed for an index that also holds a renaming, which records the equalities that have been solved; the program is never rewritten. Programs are in the normal form with pairwise distinct arguments in every atom, which `distinct` produces. The witness rule for joins can be switched off with `WITNESS = False`. Evaluation of programs and of type formulas in a concrete database, random databases that satisfy the exact-fit schema, and the abstract model of an assignment. A translation of type formulas into the programs of `type_programs.py`, which gives their typings and decides entailment under the schema. |

`type_programs.py` handles one relation variable in scope at a time: a
definition inside the scope of another one hides it. The examples of the
addendum still apply the operations of Algorithm 3 by hand. The translation in
`two_sided.py` inherits the limit: a type with several lower relations in
scope can be evaluated in a database, but its typing is not computed. With
the witness rule, the lower type of a conjunction is computed as the
definition says, with the results shared between the recursive calls. This is
exponential in the number of atoms of a join: a chain of 14 atoms takes a
second and a chain of 18 half a minute. Without the witness rule a conjunction
is typed once. Not implemented: several relation variables in scope at once in the
typing algorithm, the iteration that the third addendum sketches in Example 9,
and BDDs.

## Checks

Run a script from this directory, for example

    python3 addendum_examples.py

Each script prints what it found, and its docstring says what to expect. In
the output, `literal` is Definition 7 as printed (Reading A of the review),
`drop` is Reading B and `multi` is the repaired consensus. The times are for
one run on the machine used here.

### Behind the review

| Script | Section | Result | Time |
| --- | --- | --- | --- |
| `review_counterexamples.py` | 1, 3 | With Definition 7 as printed, `(a)` is not below the saturation of `{(a&b), (a&~b)}`, and the containments of Fig. 4 and Fig. 5 are not derived. Reading B is not monotone and misses `(a\|c)`. With the normalisation as printed, `spouse(x,y) & x = y` is not degenerate. | < 1 s |
| `review_theorem_16_random.py` | 1 | Of 527 random semantic containments, Definition 7 as printed misses 120, Reading B misses 47 and the repaired consensus none. Reading B is non-monotone on directly built comparable pairs; the other two are not. | 45 s |
| `review_definition_7_exhaustive.py` | 1 | Over three exhaustive families, Definition 7 as printed misses 14, 1,521 and 6,966 implicants, and Reading B 6, 431 and 5,382. `{(T \| {a,b}), (c)}` has four pairwise incomparable prime implicants. | 2 s |
| `review_repair_random.py` | 1 | The repaired consensus misses none of 3,069 random semantic containments. | 6.5 min |
| `review_lemmas_10_11_17.py` | 1, 2 | Items 1, 2, 4, 5 and 6 of Lemma 17 have no violation in 235,091 instances; item 3 fails in 26,600 of 45,333. No consensus is unsound. | 10 s |
| `review_algorithms_3_4.py` | 2 | On 6,000 random pairs, Algorithm 3 as printed loses a useful consensus for 2,145; for 23 with the base case corrected; for 1 with rule 3 also removed; for none once `l` and `r` are kept over whole classes. | 3 s |
| `review_algorithm_4_three_columns.py` | 2 | The three-column instance of the review, and the claim of Lemma 17(3) failing on the TTCs of Fig. 5. | < 1 s |
| `review_algorithm_4_class_search.py` | 2 | Three more instances that need `l` and `r` over whole classes. | < 1 s |
| `review_degenerate_ttcs.py` | 6 | Degenerate consensus TTCs are not below the output of Algorithm 1, and `{(a)}` has a degenerate implicant that is not below it. | < 1 s |

### Behind the addendum

| Script | Statement | Result | Time |
| --- | --- | --- | --- |
| `addendum_theorem_1_exhaustive.py` | Theorem 1 | Saturation with the full consensus family of Definition 3 misses none of 1,060,661 implicants over seven families of typings, and is sound. | 1 min |
| `addendum_lemma_5_covering.py` | Lemma 5 | 95,364 splits of a class type and 12,650 splits of a constraint, no failure. | 1 s |
| `addendum_lemma_8_pruning.py` | Lemma 8 | Parts (a), (c), (d) and (e) on random pairs, no violation. | 6 s |
| `addendum_pruned_family.py` | Lemma 8 | Each of 33,206 useful members of the full family is below a member of Consensus(τ, τ′). | 7 s |
| `addendum_saturation_exhaustive.py` | Theorem 2 | For 9,855 typings, Saturate returns exactly the prime implicants found by brute force, within the round bound. | 1.5 min |
| `addendum_saturation_exhaustive_all_J.py` | Theorem 2 | The same for the less pruned variant, with soundness and completeness counted separately. | 2 min |
| `addendum_examples.py` | Examples 1–7 | The saturations stated in Section 5. Each preserves the semantics. | < 1 s |
| `addendum_example_4.py` | Example 4 | The consensus family of the pair and its saturation. Both readings of Definition 7 miss `(a\|c)`. | < 1 s |
| `addendum_example_8_recursion.py` | Example 8 | The fixpoint iteration for the recursive type program reaches its fixpoint at the second iterate. | < 1 s |
| `addendum_example_details.py` | Examples 4, 5, 9 | The saturation trace of Example 4, the family of Example 5, and the table of Example 9: 2, 14 and 254 TTCs after 0, 2 and 4 rounds. | 15 s |
| `addendum_proposition_2_families.py` | Proposition 2 | The three lower-bound families for k ≤ 3 and m ≤ 3. | 15 s |
| `addendum_theorem_8_reduction.py` | Theorem 8 | The reduction agrees with a brute-force solver on 400 random quantified formulas. | 1 s |
| `addendum_theorem_9_reduction.py` | Theorem 9 | The reduction agrees with a brute-force search on 120 random tiling instances for the 2 × 2 square. | 2 s |

### Behind the second addendum

The statement numbers in this table are those of the second addendum.

| Script | Statement | Result | Time |
| --- | --- | --- | --- |
| `addendum2_saturation_exhaustive.py` | Theorem 2 | For 11,225 typings, Saturate returns exactly the prime implicants found by brute force, within the round bound. The same holds with the unpruned family of Definition 2. | 40 s |
| `addendum2_theorem_2_rounds_and_shapes.py` | Theorem 2(c), Example 6 | The family of Example 6 changes in 1, 2, 3 and 4 rounds for 2, 3, 4 and 5 atoms, against the bounds 3, 5, 6 and 8. For 4,018 typings, the prime implicants have pairwise distinct shapes, and their bounds contain every atom that no member excludes. | 3 s |
| `addendum2_lemma_5_soundness.py` | Lemmas 5, 9(f) | On 1,000 random pairs, no consensus of any of the three forms has a model outside its operands, for all J, S, S′ and all propositions b. Lemma 9(f) has no violation for any b. | < 1 s |
| `addendum2_lemma_6_covering.py` | Lemma 6 | 154,224 cases of (a), 25,596 of (b) and 23,228 of (c), no failure. | 1 s |
| `addendum2_lemma_9_pruning.py` | Lemma 9 | Rules (a) to (f) on 4,000 random pairs, no violation. Each of 4,553 members of the unpruned families that are not below an operand is below a member of Consensus(τ, τ′). | 4 s |
| `addendum2_without_bounds.py` | Section 3.1 | On 5,100 random pairs of TTCs without bounds, Algorithm 1 returns the family that Algorithm 1 of the addendum returns, and 1,020 saturations agree round by round. | 1 s |
| `addendum2_theorem_3_containment.py` | Theorem 3 | On 12,750 random pairs of typings, 2,059 of them semantic containments, the test T₁ <: sat(T₂) agrees with the exact semantics. | 3 s |
| `addendum2_typing_operations.py` | Section 4 | Complement, `forget`, meet, saturation and the typing of an emptiness atom agree with their semantic definitions on 1,900 random instances each. | 1 s |
| `addendum2_flat_programs.py` | Theorem 4, Lemmas 1, 2, 10 | For 4,500 random flat programs, 2,375 of them with negation and 2,160 with emptiness atoms, the computed typing has exactly the abstract models in which the program is true, and truth depends only on the abstract model. Lemma 2 holds on 2,800 random formulas. | 35 s |
| `addendum2_programs_with_definitions.py` | Theorem 4 | The same for 1,570 random programs with a definition of arity 1 or 2, 750 of them recursive. | 20 s |
| `addendum2_theorem_5_counter_models.py` | Theorem 5 | The counter-model constructions in parts (a), (b) and (d) of the proof, replayed on 9,328 models of typings, 564 counter-models of flat programs and 2,000 closed flat programs, no failure. | 1 s |
| `addendum2_hierarchy_as_hypothesis.py` | Section 8: Lemmas 12, 13, Theorem 6, Proposition 3 | On 2,420 random pairs of typings, saturating modulo the hierarchy, saturating in the free algebra with the bound pushed in, and cutting down the saturation computed without the hierarchy give the same typing and the same containment decisions; the first two take the same rounds and build the same consensus TTCs. The operations of Section 2 agree in both algebras on 1,200 instances each. Theorem 6 holds for 1,260 random programs, 260 of them with a definition, and for 700 programs under two hierarchies. The meet of two saturated typings is saturated for 2,300 pairs of one arity and 1,548 pairs with a nullary typing. Proposition 3(a)–(c) holds for 4,018 typings. The program "x and y lie in different atoms" has 14 TTCs modulo a hierarchy with four atoms and 254 without it. | 15 s |
| `addendum2_examples.py` | Examples 1–8 | The typings, consensus TTCs and saturations stated in Sections 5, 6 and 8. Enumerating abstract models confirms what the examples assert. | < 1 s |

### Behind the third addendum

The statement numbers in this table are those of the third addendum. The
schema has the extensionals `e` with the column types (a, b), `f` with (c, a)
and, in the random tests, a ternary `g` with (b, c, a). The last script uses
the schema of Theorem 2 instead.

| Script | Statement | Result | Time |
| --- | --- | --- | --- |
| `addendum3_soundness.py` | Theorem 1 | For 4,000 random programs, 1,881 of them with a negation and 2,500 with a definition, and each of the 13,566 pairs of a program and a set V of its free variables: on 30 random databases and all assignments, the projection of the program to V implies the upper type on V, and the lower type on V implies the projection. The lower type is not `false` for 6,983 pairs. In 800 of the programs more than a third of the leaves are equalities. The same holds for 11,248 indices whose renaming identifies the two free variables of a program, against the program with the renaming carried out. The generator repeats arguments in atoms, in 3,223 of the programs, and the normal form with distinct arguments agrees with the program as generated on every assignment. Replacing a relation without recursion by its body agrees with the definition in 9,634 instances from 1,500 further programs, and in a hand-made instance in which a bound variable has to be renamed. | 2 min |
| `addendum3_mutations.py` | Theorem 1 | Seventeen unsound variants of the rules each produce violations in the check above, on 1,000 programs and 12 databases. Among them are the paper's rule for negation read literally, three wrong ways to solve an equality, and an atom rule that does not fix a hidden variable in two columns. A replacement without renaming changes the truth value of the hand-made instance; the random programs do not notice it. | 4 min |
| `addendum3_paper_types.py` | Section 3, after Definition 3 | For 1,500 random programs without negation, 916 of them with a definition, and each of the 4,903 pairs of a program and a set V: on 20 random databases and all assignments, the upper type on V holds exactly where the projection to V of the paper's type of the program does. The same holds for 3,852 indices with a renaming. | 20 s |
| `addendum3_exact_fragment.py` | Proposition 3 | For 1,600 random programs that use their extensionals one column at a time, 807 with a negation, 823 with a definition and 239 with an equality under a negation, and all 4,284 pairs of a program and a set V, both types and the projection of the program to V agree on every assignment in 30 databases. For the first 800 programs they also agree without the witness rule. | 1.5 min |
| `addendum3_examples.py` | Examples 1–9, Propositions 3 to 5 | The types that the calculus returns in the examples, in the paragraph on equalities in Section 3 and in the remark after Proposition 3, and their typings. On databases for every set of at most four inhabited atoms that the schema admits, every type is sound and its typing has the models of the formula. Every type that the document calls best is tight on all abstract models that occur: 126 for no free variable, 428 for one, 1,950 for two, 117 under the hierarchy of Example 6. The types in the paragraph on equalities are tight as well, except those of the program that the paragraph gives as a loss. The lower types that the calculus returns in Examples 7 to 9 are not tight, as the document says, and the best ones stated there are; the two types in the remark after Proposition 3 are not tight either. The first lower type of Proposition 4 is tight for eight random type propositions. | 2 min |
| `addendum3_cost.py` | Section 3, cost | For the chain of k joins `e(x,y1) & e(y1,y2) & ...` with only x visible, the rules are applied 2^k − 1 times for k = 2, 4, ..., 16, and the lower type has 5k − 4 nodes. Without the witness rule they are applied k + 1 times, and the lower type is `false`. | 15 s |
| `addendum3_recursion_limits.py` | Theorem 2 | The rules of the proof, evaluated on a segment of the chain for four counter machines, derive exactly the configurations of a direct simulation, and the halting state for the two machines that halt. In 3,000 random finite databases with the schema of the theorem, each of the 6,713 elements of `a` reaches a cycle. | 4 s |

### Behind the layered account

The statement numbers in this table are those of `popl10-layers.pdf`. The
scripts use `two_sided.py` as it is. The first is about conjunctive queries
and abstract models without equalities, and it runs with two schemas: `e`,
`f` and `g` with the column types (a, b), (c, a) and (b, c, a), and with
(a, b), (b, a) and (c, c, c). The numbers in the table are those of the first
schema. The script `layers_folding.py` is about Sections 4.7 to 4.9, on folding and thin databases. The last script is about the later layers and uses the first schema,
and for Proposition 9 a schema in which `g` has the column types of `e`. The script
`layers_proof_steps.py` carries out the constructions of the remaining proofs on random instances. The script `layers_disjunctions.py` is about Section 5.1, on the frame of a disjunction; its statements are numbered D1 to D4 there.

| Script | Statement | Result | Time |
| --- | --- | --- | --- |
| `layers_rungs_0_to_2.py` | Propositions 1 to 5, Theorems 1 and 2, Lemmas 3 and 4, Examples 1 to 3 | For 18 atoms with random selections and every set of visible columns, the types of the calculus are those of Proposition 2 in all 306,318 abstract models of databases; in each of the 26,658 models of the upper type the program holds in the product database, and each of the 300,188 models outside the lower type is refuted by a database. On 600 random forests of tree queries, in flat and in nested form, both types agree with the closed forms of Proposition 4 in all 96,339 abstract models tried, and on 600 queries without a visible variable the lower type agrees with the disjunction over the roots. For 1,000 random forward tree queries, the path database of Theorem 2 is a database and refutes the query in each of the 31,677 abstract models outside the lower type that were tried; the same holds for chains of 2, 4, 6 and 8 atoms in every one of the 940 abstract models that lies outside it. For 490 tree queries that are not forward, the path database is no database in 1,931 of 16,560 such models. In Example 2 the best lower type holds in 188 abstract models in which the type of the calculus fails, and in Example 3 the type of the folded query holds for 80 sets of atoms for which it fails. For 393 queries without a visible variable that are forward from every root, a search finds a finite database that refutes the query for each of the 1,521 sets of atoms outside the lower type; Theorem 3 gives an infinite one, and the search is not an assertion of the script. | 1.5 min |
| `layers_folding.py` | Lemmas 5 to 7, Theorems 3 and 4, Proposition 6, Corollary 2, Proposition 11, Examples 4 and 5 | With `e` and `f` of the first schema: of 400 random conjunctive queries with one or two visible variables, 300 must hold nowhere by Theorem 4(a) (219 by a cycle that survives folding), and they fail at the roots of a thin database in all 7,335 abstract models tried; the other 100 fold to forests of tree queries, where the calculus on the folding agrees with the closed forms and each of the 1,492 abstract models outside them is refuted by a thin database. The same holds for 300 queries made from folded queries by copying atoms. For 287 queries with a cycle the lower type of the calculus is false in all 5,942 abstract models, and the best lower type holds in 49 of them. For 346 tree queries without a visible variable (after folding) and 2,768 sets of atoms, the closed form, the calculus and an independent decision procedure on grown databases agree; outside the type, 1,172 grown databases built by the rule of the proof of Theorem 3 have no match. The finite database of Lemma 7, built with shorter histories than the lemma asks for, is a database in which the query fails in all 1,752 cases with visible variables and all 498 cases without that were tried; with histories as deep as the lemma states, in 571 and 351 of these cases, the others being too large to build. A search for finite databases without a match succeeds for 129 of 131 sets and is not an assertion. Two further schemas, one with a ternary extensional, give the same results. | 8 to 13 min |
| `layers_rungs_3_to_7.py` | Propositions 7 to 10, 12 and 15, Corollaries 3 and 4, Definition 6, Examples 6 to 10 | For 300 random programs without negation on each of the layers 3, 4 and 5 and every set V of their free variables, 971, 918 and 949 pairs, the upper type holds in an abstract model with equalities exactly if the projection holds in the largest database with that abstract model, in 12,026, 11,118 and 11,725 models. For 200 pairs of forward tree queries, without and with the equality of their roots, both types agree with the closed forms in 20,932 abstract models with equalities. For 400 disjunctions of forward tree queries with different entries at the root, the lower type is the disjunction of the closed forms, and each of the 8,385 abstract models outside it is refuted by the union of the path databases; with a common entry the construction does not apply in 1,403 of 8,230 models. For 400 forward tree queries the two types of the negated query are the negated closed forms in 11,425 abstract models. For 300 tree queries and 2,270 sets of atoms that satisfy the foreign-key conditions, the query, both closed forms and the type of the root agree, in 7,096 abstract models and at 42,764 elements of random databases. In Example 6 the best lower type holds in 336 abstract models in which the type of the calculus fails, and in Example 8 in 24; in Example 10 the upper type and the best upper type differ in 188 abstract models. For Proposition 9, 336 abstract models separate the two disjunctions. For Definition 6, the universal quantifier of a witness term agrees with the conjunction over atoms that it abbreviates for 400 inner types at 9,335 assignments in random databases. | 40 s |
| `layers_disjunctions.py` | Theorem D2, Propositions D3 and D4, Example 6 | For 400 disjunctions of forward tree queries with one root and 200 disjunctions of forests with two roots: where the frame type holds at elements of random databases the disjunction holds (7,095 and 18,610 assignments), and each of the 2,405 and 4,989 abstract models outside it is refuted by the finite database of the proof. The lower type of the calculus for the joined form is the frame type in all 4,756 and 8,033 abstract models; for the disjunction as written it fails in 34 and 120 models in which the frame type holds. For a program with three disjuncts that is equivalent to a(x), the calculus misses 402 of 482 abstract models as written, 336 after merging two disjuncts, and none on the joined form. For 300 disjunctions of two conjunctive queries, the frame type of their foldings implies the disjunction in random databases, and each of the 2,191 abstract models outside it is refuted by a thin database. For 400 formulas in disjunctive normal form, the frame type of the matching disjunction of chain queries holds exactly for the tautologies. | 40 s |
| `layers_proof_steps.py` | Lemmas 8, 9 and 10, the facts about forests in Section 4.7, Theorem 7 | For 400 types with equalities, the truth value at 34,841 pairs of a database and an assignment is that in the canonical database of the abstract model; identifying the values of two variables keeps a database and the type, in 5,740 cases; the formula of Lemma 8(c) holds in exactly the abstract models above. For 150 programs on each of the layers 4 and 5, the projection holds in the canonical database where it holds in a database (2,043 and 2,198 cases), and the database of pairs in the proof of Lemma 9(b) is a database with the abstract model asked for from which the projection is carried back (2,343 and 2,530 cases). For 400 programs with negation, Lemma 10 holds on 4,439 groups of sampled databases with one abstract model. In 400 random forests, 12,356 walks that never go back visit nothing twice and rise and then fall, and 5,727 families of subtrees that meet pairwise have a common vertex. For Theorem 7, programs of layer 5 are preserved when two elements are identified (5,634 assignments), a segment of the integers maps to each of 545 elements of a in 300 finite databases, the configurations derived on the segment are derived at the image, and for two machines that halt the program holds at every element. | 15 s |

The random tests are seeded, so repeated runs print the same numbers. Python
3.11, 3.12 and 3.13 printed identical results for every script, except that
`review_repair_random.py` was run with 3.13 only.

These checks support the proofs in the three addenda and in the layered
account and do not replace them.
In the addendum, the upper bounds of Section 6 and the EXPTIME-hardness
argument of Theorem 10 have no mechanical check. In the second addendum,
Propositions 1, 2 and 3(d) and the complexity classes of Theorem 5 have none.
In the third addendum, Propositions 1, 2 and 6 and the undecidability in
Theorem 2 have none, and tightness of a type is tested on sampled databases,
which supports the statements about best types and does not prove them. In
the layered account, best types are checked on all abstract models over eight
atoms for single atoms and for the examples, and on samples for random
queries. Its soundness theorems for layers 4 to 6, its Proposition 13 and its
Theorem 7 are statements of the third addendum and have their checks there.

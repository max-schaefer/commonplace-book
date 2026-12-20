# Reference implementation

A small Python model of Sections 3–5 of the paper and of the repaired
saturation algorithm of the addendum, with the scripts that produced the
counterexamples and checks quoted in the review and the addendum.

It needs Python 3 and nothing beyond the standard library.

Type propositions are stored as sets of atoms, an atom being a truth
assignment to the type symbols that satisfies the hierarchy. Semantic
entailment between typings is decided exactly, by enumerating the atom of each
variable, the equality pattern among the variables, and the set of inhabited
atoms. This limits the model to very small type algebras and arities. That is
enough for counterexamples and exhaustive checks, and not meant for real
programs.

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

Not implemented: Algorithm 3 of the addendum as a function on type programs
(the examples apply its operations by hand), type inference from Datalog
programs, and BDDs.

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

The random tests are seeded, so repeated runs print the same numbers. Python
3.11, 3.12 and 3.13 printed identical results for every script, except that
`review_repair_random.py` was run with 3.13 only.

These checks support the proofs in the addendum and do not replace them. The
upper bounds of Section 6 and the EXPTIME-hardness argument of Theorem 10 have
no mechanical check.

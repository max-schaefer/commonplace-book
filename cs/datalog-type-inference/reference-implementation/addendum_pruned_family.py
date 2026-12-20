"""The consequence of Lemma 8 of the addendum, on random pairs of TTCs: every useful member of
the full consensus family is below a member of the pruned family.

The full family is ttc.consJ_multi over all non-empty J, that is every S and S' of
Definition 3.  A member is useful if it is neither degenerate nor below an operand.  Both
pruned families are tested: Consensus of Algorithm 1 and the variant with all J.

Expected: 33,206 useful members, none uncovered by either family.
"""
import ttc, random
from ttc import *
from repaired import *
from randgen import rand_ttc

random.seed(8)
tot = bad_alg1 = bad_allJ = fam_full = fam_alg1 = fam_allJ = 0
for syms, h in ((['a', 'b'], None), (['a', 'b', 'c'], lambda v: not (v['a'] and v['c']))):
    ttc.W = World(syms, h) if h else World(syms)
    for _ in range(3000):
        n = random.choice([1, 2, 3])
        t1, t2 = rand_ttc(n, 3), rand_ttc(n, 3)
        alg1, _ = consensus(t1, t2)
        allj, _ = consensus_all_J(t1, t2)
        fam_alg1 += len(alg1); fam_allJ += len(allj)
        for J in allJ(n):
            if not J: continue
            full = consJ_multi(t1, t2, J)
            fam_full += len(full)
            for x in full:
                if degenerate(x) or leq(x, t1) or leq(x, t2): continue
                tot += 1
                if not any(leq(x, y) for y in alg1): bad_alg1 += 1
                if not any(leq(x, y) for y in allj): bad_allJ += 1
print(f"useful members of the full family: {tot}")
print(f"  not covered by Consensus (Algorithm 1): {bad_alg1}")
print(f"  not covered by the variant with all J:  {bad_allJ}")
print(f"family sizes, summed over the pairs: full {fam_full} (counted per J), "
      f"Algorithm 1 {fam_alg1}, variant with all J {fam_allJ}")

"""Theorem 1 of the addendum, checked against the exact semantics on small type algebras.

For every typing T2 in a family and every TTC psi of that arity, this compares "psi is an
implicant of T2" with "psi is below a member of sat(T2)".  The saturation is ttc.sat, the loop
of the paper's Algorithms 1 and 2, with the consensus chosen by the mode:

    python3 addendum_theorem_1_exhaustive.py           the repaired consensus of Definition 3
                                                       for all J, S and S', without pruning
    python3 addendum_theorem_1_exhaustive.py literal   Definition 7 of the paper as printed
    python3 addendum_theorem_1_exhaustive.py drop      Reading B of the review

Expected for the repaired consensus: 1,060,661 implicant checks in seven runs, with missed=0
and soundness violations=0 in each.  Takes about a minute.  For the other two modes see
review_definition_7_exhaustive.py.
"""
import ttc, itertools, random, time, sys
from ttc import *
from enumeration import all_ttcs, all_models, modelset

def run(label, syms, h, n, sizes, sample=None, seed=0, mode='multi'):
    """Check all typings with k members for k in sizes; sample[k] random ones if given."""
    ttc.W = World(syms, h) if h else World(syms)
    TT = all_ttcs(n)
    models = all_models(n)
    ms = {t: modelset(t, models) for t in TT}
    rnd = random.Random(seed)
    t0 = time.time()
    typings = set()
    for k in sizes:
        if sample is None or sample.get(k) is None:
            for comb in itertools.combinations(TT, k):
                typings.add(maxbot(comb))
        else:
            for _ in range(sample[k]):
                typings.add(maxbot(rnd.sample(TT, k)))
    nT = cont = missed = unsound = notclosed = 0
    worst = 0
    for T2 in typings:
        nT += 1
        S = sat(T2, n, mode)
        worst = max(worst, len(S))
        u2 = 0
        for t in T2: u2 |= ms[t]
        us = 0
        for t in S: us |= ms.get(t) if t in ms else modelset(t, models)
        if us != u2: unsound += 1
        for psi in TT:
            if ms[psi] & ~u2 == 0:
                cont += 1
                if not any(leq(psi, u) for u in S): missed += 1
            else:
                if any(leq(psi, u) for u in S): unsound += 1
    print(f"{label}: atoms={ttc.W.m} arity={n} TTCs={len(TT)} typings={nT} "
          f"implicant checks={cont} missed={missed} soundness violations={unsound} "
          f"largest sat={worst} ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else 'multi'
    one = (['a'], None)
    three = (['a', 'b'], lambda v: not (v['a'] and v['b']))   # 3 atoms
    four = (['a', 'b'], None)                                  # 4 atoms
    run("exhaustive", *one, 1, [1, 2, 3, 4], mode=mode)
    run("exhaustive", *one, 2, [1, 2, 3], mode=mode)
    run("exhaustive", *three, 1, [1, 2], mode=mode)
    run("sampled   ", *three, 1, [3, 4], sample={3: 3000, 4: 2000}, mode=mode)
    run("sampled   ", *one, 3, [2, 3], sample={2: 1500, 3: 1500}, mode=mode)
    run("sampled   ", *three, 2, [2, 3], sample={2: 1200, 3: 600}, mode=mode)
    run("sampled   ", *four, 1, [2, 3], sample={2: 1500, 3: 600}, mode=mode)

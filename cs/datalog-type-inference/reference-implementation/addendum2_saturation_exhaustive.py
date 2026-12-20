"""Theorem 2 of the second addendum, checked by brute force on small type algebras.

For every typing in a family, Saturate must return exactly the set of prime implicants, which
is computed here by enumerating all bounded TTCs and all abstract models, and the number of
rounds must respect the bound W_E(T).  Both the pruned family of Algorithm 1 and the unpruned
family Cons of Definition 2 are run.  The last four runs are typings without columns, where
everything is carried by the constraints and the bound.

Expected: 11,225 typings in twelve runs, no differing result and no round-bound violation for
either family.
"""
import random, time, itertools
import bounded, ttc
from bounded import *

def maxb(S):
    S = [t for t in set(S) if not degenerate(t)]
    return frozenset(t for t in S if not any(u != t and bleq(t, u) for u in S))

def run(label, syms, h, n, sizes, sample=None, seed=0, full=True):
    ttc.W = World(syms, h) if h else World(syms)
    TT = all_bttcs(n); models = all_models(n); ms = {t: modelset(t, models) for t in TT}
    rnd = random.Random(seed); t0 = time.time(); typings = set()
    for k in sizes:
        if sample is None or sample.get(k) is None:
            for comb in itertools.combinations(TT, k): typings.add(maxb(comb))
        else:
            for _ in range(sample[k]): typings.add(maxb(rnd.sample(TT, k)))
    bad = badf = rb = rbf = maxr = maxrf = w1 = w2 = 0
    for T2 in typings:
        S, rounds, built = bsaturate(T2); w1 += built
        u2 = 0
        for t in T2: u2 |= ms[t]
        impl = [psi for psi in TT if ms[psi] & ~u2 == 0]
        primes = frozenset(p for p in impl if not any(q != p and bleq(p, q) for q in impl))
        E0 = excluded(breduce(T2))
        W = max((bweight(p, E0) for p in primes), default=0)
        bad += S != primes; rb += rounds > W; maxr = max(maxr, rounds)
        if full:
            Sf, roundsf, builtf = bsaturate(T2, bconsensus_full); w2 += builtf
            badf += Sf != primes; rbf += roundsf > W; maxrf = max(maxrf, roundsf)
    print(f"{label}: atoms={ttc.W.m} arity={n} TTCs={len(TT)} typings={len(typings)} | pruned: differing={bad} "
          f"round-bound violations={rb} max rounds={maxr} built={w1}" +
          (f" | full: differing={badf} round-bound violations={rbf} max rounds={maxrf} built={w2}" if full else "") +
          f" ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    one = (['a'], None); three = (['a', 'b'], lambda v: not (v['a'] and v['b'])); four = (['a', 'b'], None)
    run("exhaustive", *one, 1, [1, 2, 3, 4])
    run("exhaustive", *one, 2, [1, 2])
    run("exhaustive", *three, 1, [1, 2])
    run("sampled   ", *one, 2, [3, 4], sample={3: 1500, 4: 800})
    run("sampled   ", *three, 1, [3, 4], sample={3: 2000, 4: 800})
    run("sampled   ", *three, 2, [2, 3], sample={2: 400, 3: 150})
    run("sampled   ", *four, 1, [2, 3], sample={2: 400, 3: 150})
    run("sampled   ", *one, 3, [2, 3], sample={2: 300, 3: 100})
    # typings without columns
    run("exhaustive", *one, 0, [1, 2, 3, 4])
    run("exhaustive", *three, 0, [1, 2, 3])
    run("sampled   ", *three, 0, [4, 5], sample={4: 1500, 5: 1000})
    run("sampled   ", *four, 0, [2, 3, 4], sample={2: 600, 3: 400, 4: 200})

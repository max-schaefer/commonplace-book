"""Theorem 2 of the addendum, checked by brute force on small type algebras.

For every typing in a family, saturate (Algorithms 1 and 2) must return exactly the set of
prime implicants, which is computed here by enumerating all TTCs and all abstract models, and
the number of rounds must respect the bound W(T).  Also reports how many consensus TTCs
Algorithm 1 builds, against the variant that tries every J.

Expected: 9,855 typings in seven runs, no differing result and no round-bound violation.
Takes a minute or two.
"""
import ttc, itertools, random, time
from ttc import *
from repaired import *
from enumeration import all_ttcs, all_models, modelset

def run(label, syms, h, n, sizes, sample=None, seed=0):
    ttc.W = World(syms, h) if h else World(syms)
    TT = all_ttcs(n); models = all_models(n)
    ms = {t: modelset(t, models) for t in TT}
    rnd = random.Random(seed); t0 = time.time()
    typings = set()
    for k in sizes:
        if sample is None or sample.get(k) is None:
            for comb in itertools.combinations(TT, k): typings.add(maxbot(comb))
        else:
            for _ in range(sample[k]): typings.add(maxbot(rnd.sample(TT, k)))
    bad = rb = w1 = w2 = 0; maxr = 0
    for T2 in typings:
        S, rounds, work = saturate(T2, consensus)
        _, _, work0 = saturate(T2, consensus_all_J)
        w1 += work; w2 += work0; maxr = max(maxr, rounds)
        u2 = 0
        for t in T2: u2 |= ms[t]
        imps = [t for t in TT if ms[t] & ~u2 == 0]
        primes = frozenset(t for t in imps if not any(u != t and leq(t, u) for u in imps))
        bad += primes != S
        W = max((weight(t) for t in S), default=0)
        rb += rounds > W
    print(f"{label}: atoms={ttc.W.m} arity={n} typings={len(typings)} results differing from the set of prime implicants={bad} "
          f"round-bound violations={rb} max rounds={maxr} consensus TTCs built {w1} (variant with all J: {w2}) ({time.time()-t0:.0f}s)", flush=True)

one = (['a'], None); three = (['a', 'b'], lambda v: not (v['a'] and v['b'])); four = (['a', 'b'], None)
run("exhaustive", *one, 1, [1, 2, 3, 4])
run("exhaustive", *one, 2, [1, 2, 3])
run("exhaustive", *three, 1, [1, 2])
run("sampled   ", *three, 1, [3, 4], sample={3: 3000, 4: 2000})
run("sampled   ", *one, 3, [2, 3], sample={2: 1500, 3: 1500})
run("sampled   ", *three, 2, [2, 3], sample={2: 1200, 3: 600})
run("sampled   ", *four, 1, [2, 3], sample={2: 800, 3: 300})

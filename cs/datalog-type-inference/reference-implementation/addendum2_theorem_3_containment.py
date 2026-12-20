"""Theorem 3 of the second addendum on random pairs of bounded typings.

[T1] |= [T2], decided exactly by enumerating abstract models, must hold iff T1 <: sat(T2), and
saturation must not change the set of models.

Expected: 12,750 pairs over type algebras with three to five atoms, 2,059 of them semantic
containments; none missed, none wrongly accepted, no semantics changed.
"""
import random, time
import bounded, ttc
from bounded import *
from bounded_randgen import rand_bttc

if __name__ == "__main__":
    for syms, h, arities, trials in ((['a', 'b'], lambda v: not (v['a'] and v['b']), [1, 2], 6000), (['a', 'b'], None, [1, 2], 5000),
                                     (['a', 'b'], None, [3], 250),
                                     (['a', 'b', 'c'], lambda v: sum(v.values()) <= 1 or (v['a'] and v['c'] and not v['b']), [1, 2], 1500)):
        ttc.W = World(syms, h) if h else World(syms)
        random.seed(4)
        ms = {n: all_models(n) for n in arities}
        cont = missed = wrong = changed = 0; t0 = time.time()
        for _ in range(trials):
            n = random.choice(arities)
            T1 = breduce({rand_bttc(n) for _ in range(random.randrange(1, 3))})
            T2 = breduce({rand_bttc(n) for _ in range(random.randrange(1, 4))})
            S2, _, _ = bsaturate(T2)
            m1, m2 = models_of(T1, ms[n]), models_of(T2, ms[n])
            if models_of(S2, ms[n]) != m2: changed += 1
            sem = (m1 & ~m2) == 0; syn = btleq(T1, S2)
            cont += sem; missed += sem and not syn; wrong += syn and not sem
        print(f"atoms={ttc.W.m} arities={arities}: {trials} pairs, semantic containments {cont}, missed {missed}, "
              f"wrongly accepted {wrong}, semantics changed by saturation {changed} ({time.time()-t0:.0f}s)", flush=True)

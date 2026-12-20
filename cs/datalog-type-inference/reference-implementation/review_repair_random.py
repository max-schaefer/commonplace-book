"""A larger completeness test of the repaired consensus on random typings, with ttc.sat in mode
'multi': no semantic containment is missed and saturation preserves the semantics.

Expected: "missed 0, semantics changed 0" in all four runs, 3,069 containments in all.  This
is the slowest check: it takes six or seven minutes.
"""
import ttc, random, itertools, time
from ttc import *
from randgen import rand_ttc, rand_typing

print("=== suggested repair (multi-valued consensus): larger completeness test ===")
for syms, h, arities, trials in ((['a', 'b'], None, [1, 2], 12000), (['a', 'b'], None, [3], 400),
                                 (['a', 'b', 'c'], None, [1, 2], 2500),
                                 (['a', 'b', 'c'], lambda v: (not v['a'] or v['c']) and not (v['a'] and v['b']), [1, 2], 4000)):
    ttc.W = World(syms, h) if h else World(syms)
    random.seed(3)
    fails = cont = bad = 0; t0 = time.time()
    for _ in range(trials):
        n = random.choice(arities)
        T1, T2 = rand_typing(n, 2), rand_typing(n, 3)
        S2 = sat(T2, n, 'multi')
        if not (entails(S2, T2, n) and entails(T2, S2, n)): bad += 1
        if entails(T1, T2, n):
            cont += 1; fails += not tleq(T1, S2)
    print(f"  syms={syms} atoms={ttc.W.m} arities={arities}: containments {cont}, missed {fails}, semantics changed {bad}  ({time.time()-t0:.0f}s)")

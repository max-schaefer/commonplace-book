"""Lemma 11 on comparable pairs of TTCs built directly, and Theorem 16 on random typings: how
many semantic containments [T1] |= [T2] does the test T1 <: sat(T2) miss?

Expected for two type symbols: of 527 containments, Definition 7 as printed misses 120,
Reading B misses 47 and the repaired consensus misses none.  Only Reading B is non-monotone.
Takes about a minute.
"""
import ttc, random, itertools, time
from ttc import *
from randgen import rand_ttc, rand_typing

random.seed(7)

def weaken(t):
    """A random TTC above t: coarser column types, a finer partition, fewer and weaker constraints."""
    W = ttc.W
    comps, part, C = t
    n = len(comps)
    newpart = random.choice([p for p in setparts(n) if all(part[p[i]] == part[i] for i in range(n))])
    grow = {r: comps[r] | random.randrange(0, W.top + 1) for r in sorted(set(part))}
    c2 = [grow[part[i]] for i in range(n)]
    C2 = {c | random.randrange(0, W.top + 1) for c in sorted(C) if random.random() < 0.7}
    return mk(c2, [(i, newpart[i]) for i in range(n)], C2)

print("=== Lemma 11 stress: comparable pairs constructed directly ===")
for syms in (['a', 'b'], ['a', 'b', 'c']):
    ttc.W = World(syms)
    for mode in ['literal', 'drop', 'multi']:
        nonmono = tot = 0
        for _ in range(1500):
            n = random.choice([1, 2])
            s, t = rand_ttc(n), rand_ttc(n)
            sp, tp = weaken(s), weaken(t)
            if not (leq(s, sp) and leq(t, tp)): continue
            for J in allJ(n):
                res = consJ_multi(s, t, J) if mode == 'multi' else {consJ(s, t, J, mode)}
                resp = consJ_multi(sp, tp, J) if mode == 'multi' else {consJ(sp, tp, J, mode)}
                for x in res:
                    if degenerate(x): continue
                    tot += 1
                    nonmono += not any(leq(x, y) for y in resp)
            # existential consensus
            x, y = consE(s, t), consE(sp, tp)
            if not degenerate(x):
                tot += 1; nonmono += not leq(x, y)
        print(f"  {len(syms)} symbols  mode={mode:8s} non-monotone: {nonmono}/{tot}")

print("\n=== Theorem 16 on random typings: [T1]|=[T2] but T1 not <: sat(T2) ===")
for syms, trials in ((['a', 'b'], 2500), (['a', 'b', 'c'], 600)):
    ttc.W = World(syms)
    for mode in ['literal', 'drop', 'multi']:
        random.seed(11)
        fails = cont = unsound_sat = 0; ex = None
        t0 = time.time()
        for _ in range(trials):
            n = random.choice([1, 2])
            T1, T2 = rand_typing(n, 2), rand_typing(n, 3)
            S2 = sat(T2, n, mode)
            if not (entails(S2, T2, n) and entails(T2, S2, n)): unsound_sat += 1
            if entails(T1, T2, n):
                cont += 1
                if not tleq(T1, S2):
                    fails += 1
                    if ex is None: ex = (T1, T2)
        print(f"  {len(syms)} symbols  mode={mode:8s} semantic containments: {cont:4d}  missed by T1<:sat(T2): {fails:4d}  sat changed semantics: {unsound_sat}   ({time.time()-t0:.0f}s)")

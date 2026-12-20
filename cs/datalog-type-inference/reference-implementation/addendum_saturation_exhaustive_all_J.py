"""The check of addendum_saturation_exhaustive.py for the variant saturate_all_J, in more
detail: every implicant is below a member of the result (missed), the result has the same
models and nothing below it is a non-implicant (unsound), the result is the set of prime
implicants, and the round bound holds.

Expected: missed=0, unsound=0, sat!=primes=0 and round-bound violations=0 in all seven runs.
Takes about two minutes.
"""
import ttc, itertools, random, time, sys
from ttc import *
from repaired import *
from enumeration import all_ttcs, all_models, modelset

def run(label, syms, h, n, sizes, sample=None, seed=0):
    ttc.W = World(syms, h) if h else World(syms)
    TT = all_ttcs(n)
    models = all_models(n)
    ms = {t: modelset(t, models) for t in TT}
    rnd = random.Random(seed)
    t0 = time.time()
    typings = set()
    for k in sizes:
        if sample is None or sample.get(k) is None:
            for comb in itertools.combinations(TT, k): typings.add(maxbot(comb))
        else:
            for _ in range(sample[k]): typings.add(maxbot(rnd.sample(TT, k)))
    cont = missed = unsound = diff = rb = maxr = 0
    worst = 0; multishape = 0
    for T2 in typings:
        S, rounds = saturate_all_J(T2)
        worst = max(worst, len(S)); maxr = max(maxr, rounds)
        if len({shape(t) for t in S}) != len(S): multishape += 1
        W = max((weight(t) for t in S), default=0)
        if rounds > W: rb += 1
        u2 = 0
        for t in T2: u2 |= ms[t]
        us = 0
        for t in S: us |= ms[t]
        if us != u2: unsound += 1
        cover = set()
        for psi in TT:
            below = any(leq(psi, u) for u in S)
            if ms[psi] & ~u2 == 0:
                cont += 1; missed += not below
            else:
                unsound += below
        # canonical form: equals the set of maximal implicants
        imps = [t for t in TT if ms[t] & ~u2 == 0]
        primes = frozenset(t for t in imps if not any(u != t and leq(t, u) for u in imps))
        if primes != S: diff += 1
    print(f"{label}: atoms={ttc.W.m} arity={n} TTCs={len(TT)} typings={len(typings)} implicant checks={cont} "
          f"missed={missed} unsound={unsound} sat!=primes={diff} round-bound violations={rb} max rounds={maxr} "
          f"largest sat={worst} ({time.time()-t0:.0f}s)", flush=True)

one = (['a'], None)
three = (['a', 'b'], lambda v: not (v['a'] and v['b']))
four = (['a', 'b'], None)
run("exhaustive", *one, 1, [1, 2, 3, 4])
run("exhaustive", *one, 2, [1, 2, 3])
run("exhaustive", *three, 1, [1, 2])
run("sampled   ", *three, 1, [3, 4], sample={3: 3000, 4: 2000})
run("sampled   ", *one, 3, [2, 3], sample={2: 1500, 3: 1500})
run("sampled   ", *three, 2, [2, 3], sample={2: 1200, 3: 600})
run("sampled   ", *four, 1, [2, 3], sample={2: 1500, 3: 600})

"""Lemma 17 of the paper item by item, and Lemmas 10 and 11, on random pairs of TTCs.

Lemma 17 is tested with Definition 7 as printed.  Lemma 10 (soundness) and Lemma 11
(monotonicity) are tested for the two readings of Definition 7 and for the repaired consensus.

Expected: items 1, 2, 4, 5 and 6 have no violation in about 235,000 instances, item 3 fails
in 26,600 of 45,333.  No consensus is unsound, and only mode 'drop' is non-monotone.
"""
import ttc, random, itertools
from ttc import *
from randgen import rand_ttc

# ---------- Lemma 17, Definition 7 as printed ----------
print("=== Lemma 17 (literal Def. 7), random TTC pairs ===")
ttc.W = World(['a', 'b'])
W = ttc.W
bad = {k: 0 for k in range(1, 7)}; tried = {k: 0 for k in range(1, 7)}; ex3 = None
for _ in range(20000):
    n = random.choice([2, 3])
    t1, t2 = rand_ttc(n), rand_ttc(n)
    c1, c2 = t1[0], t2[0]
    Nbot = {i for i in range(n) if c1[i] & c2[i] == 0}
    cl = closure(n, ppairs(t1) + ppairs(t2))
    for J in allJ(n):
        A = B = W.top
        for j in J: A &= c1[j]; B &= c2[j]
        cj = consJ(t1, t2, J)
        if not Nbot <= J:
            tried[1] += 1; bad[1] += not degenerate(cj)
        if A == 0 or B == 0:
            for Jp in allJ(n):
                if J <= Jp:
                    tried[2] += 1; x = consJ(t1, t2, Jp); bad[2] += not (leq(x, t1) or leq(x, t2))
        for l in range(n):
            if l not in J and A & ~c1[l] == 0 and B & ~c2[l] == 0:
                tried[3] += 1
                x = consJ(t1, t2, J | {l})
                if not leq(x, cj) and not degenerate(x):
                    bad[3] += 1
                    if ex3 is None and n == 2: ex3 = (t1, t2, set(J), l, x, cj)
        if A & ~B == 0 or B & ~A == 0:
            tried[4] += 1; bad[4] += not (leq(cj, t1) or leq(cj, t2))
        for j in J:
            for jp in range(n):
                if jp not in J and cl[j] == cl[jp]:
                    tried[5] += 1; bad[5] += not leq(cj, consJ(t1, t2, J | {jp}))
    if Nbot:
        tried[6] += 1; bad[6] += not degenerate(consE(t1, t2))
for k in range(1, 7): print(f"  item {k}: {bad[k]} violations out of {tried[k]} instances")
print("  first item-3 violation (masks over atoms", W.atoms, "):", ex3)

# ---------- Lemma 10 / Lemma 11 ----------
print("\n=== Lemma 10 (soundness) and Lemma 11 (monotonicity), random ===")
ttc.W = World(['a', 'b'])
for mode in ['literal', 'drop', 'multi']:
    unsound = nonmono = tot = totm = 0
    for _ in range(4000):
        n = random.choice([1, 2])
        s, t = rand_ttc(n), rand_ttc(n)
        sp, tp = rand_ttc(n), rand_ttc(n)
        for J in allJ(n):
            res = consJ_multi(s, t, J) if mode == 'multi' else {consJ(s, t, J, mode)}
            for x in res:
                tot += 1
                if not degenerate(x) and not entails({x}, {s, t}, n): unsound += 1
            if leq(s, sp) and leq(t, tp):
                resp = consJ_multi(sp, tp, J) if mode == 'multi' else {consJ(sp, tp, J, mode)}
                for x in res:
                    if degenerate(x): continue
                    totm += 1
                    if not any(leq(x, y) for y in resp): nonmono += 1
    print(f"  mode={mode:8s} unsound: {unsound}/{tot}   non-monotone: {nonmono}/{totm}")

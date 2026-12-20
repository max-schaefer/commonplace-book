"""Lemma 5 (soundness) and Lemma 9(f) of the second addendum on random pairs of bounded TTCs.

Every model of a consensus satisfies one of its operands: for the first form with every J, S
and S', for the existential consensus, and for the third form with every proposition b.
Lemma 9(f): tau (+)^b tau' is below tau (+)^b0 tau', where b0 is the meet of the proper
constraints of tau' above b, and tau (+)^top tau' is below tau'.

Expected: 1,000 pairs; no unsound consensus among 8,956 of the first form, 1,000 existential
and 10,400 of the third form; no violation of Lemma 9(f).
"""
import random
import bounded, ttc
from bounded import *
from bounded_randgen import rand_bttc

if __name__ == "__main__":
    random.seed(77)
    cnt = {'J': 0, 'E': 0, 'b': 0, 'f': 0, 'top': 0}; bad = dict.fromkeys(cnt, 0); pairs = 0
    for syms, h, trials in ((['a', 'b'], lambda v: not (v['a'] and v['b']), 700), (['a', 'b'], None, 300)):
        ttc.W = World(syms, h) if h else World(syms); top = ttc.W.top
        models = {n: all_models(n) for n in (0, 1, 2)}
        for _ in range(trials):
            n = random.choice([0, 1, 2])
            t1, t2 = rand_bttc(n, pbound=0.7), rand_bttc(n, pbound=0.7)
            if degenerate(t1) or degenerate(t2): continue
            pairs += 1
            both = modelset(t1, models[n]) | modelset(t2, models[n])
            for J in allJ(n):
                if not J: continue
                for S1 in subsets(t1[2]):
                    for S2 in subsets(t2[2]):
                        cnt['J'] += 1; bad['J'] += bool(modelset(bconsJS(t1, t2, J, S1, S2), models[n]) & ~both)
            cnt['E'] += 1; bad['E'] += bool(modelset(bconsE(t1, t2), models[n]) & ~both)
            for b in range(0, top + 1):
                x = bconsB(t1, t2, b)
                cnt['b'] += 1; bad['b'] += bool(modelset(x, models[n]) & ~both)
                # Lemma 9(f): replace b by the meet b0 of the proper constraints of t2 above b (top if none)
                b0 = top
                for c in t2[2]:
                    if c not in t2[0] and b & ~c == 0: b0 &= c
                cnt['f'] += 1; bad['f'] += not (degenerate(x) or bleq(x, bconsB(t1, t2, b0)))
            cnt['top'] += 1; bad['top'] += not (degenerate(bconsB(t1, t2, top)) or bleq(bconsB(t1, t2, top), t2))
    print(f"pairs: {pairs}; first form: {bad['J']} unsound in {cnt['J']}; existential: {bad['E']} unsound in {cnt['E']}; "
          f"third form, all propositions b: {bad['b']} unsound in {cnt['b']}")
    print(f"Lemma 9(f) for all propositions b: {bad['f']} violations in {cnt['f']}; "
          f"consensus on top below the second operand: {bad['top']} violations in {cnt['top']}")

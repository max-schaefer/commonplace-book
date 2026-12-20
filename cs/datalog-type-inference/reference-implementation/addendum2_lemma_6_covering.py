"""Lemma 6 of the second addendum (covering), checked exhaustively on small type algebras.

For every bounded TTC psi and every way of splitting it as in the lemma -- (a) the type of a
class into two parts, (b) a constraint into two parts, (c) on an atom of the bound that lies in
no column type and no constraint -- and for all TTCs above the two parts: psi is below the TTC
that the lemma names, and a consensus has no model outside its operands.  In case (c) the TTC
is the first operand itself when its bound contains the atom ('c-direct'), and the third
consensus form otherwise ('c-consensus').

Expected: 154,224 cases of (a), 25,596 of (b), 19,169 direct and 4,059 consensus cases of (c),
no failure and no unsound result.
"""
import itertools, time
import bounded, ttc
from bounded import *

def run(syms, h, n):
    ttc.W = World(syms, h) if h else World(syms); W = ttc.W
    TT = all_bttcs(n); models = all_models(n); ms = {t: modelset(t, models) for t in TT}
    above = {t: [u for u in TT if bleq(t, u)] for t in TT}
    t0 = time.time()
    cases = {'a': 0, 'b': 0, 'c-direct': 0, 'c-consensus': 0}; fail = dict.fromkeys(cases, 0); unsound = 0
    def ms_of(t): return ms[t] if t in ms else modelset(t, models)
    for psi in TT:
        comps, part, D, g = psi
        pairs = [(i, part[i]) for i in range(n)]
        # (a) split the type of a class
        for r in sorted(set(part)):
            x = comps[r]; K = frozenset(i for i in range(n) if part[i] == r)
            for a in range(1, x):
                if a & ~x: continue
                for b in range(1, x):
                    if b & ~x or (a | b) != x: continue
                    p1 = bnorm(tuple(a if i in K else comps[i] for i in range(n)), pairs, set(D) | {a}, g)
                    p2 = bnorm(tuple(b if i in K else comps[i] for i in range(n)), pairs, set(D) | {b}, g)
                    for f1 in above[p1]:
                        S1 = frozenset(c for c in f1[2] if not any(x_ & ~c == 0 for x_ in D))
                        for f2 in above[p2]:
                            S2 = frozenset(c for c in f2[2] if not any(x_ & ~c == 0 for x_ in D))
                            rho = bconsJS(f1, f2, K, S1, S2)
                            cases['a'] += 1
                            if degenerate(rho) or not bleq(psi, rho): fail['a'] += 1
                            if ms_of(rho) & ~(ms[f1] | ms[f2]): unsound += 1
        # (b) split a constraint
        for c in D:
            for a in range(1, c):
                if a & ~c: continue
                for b in range(1, c):
                    if b & ~c or (a | b) != c: continue
                    p1 = bnorm(comps, pairs, (set(D) - {c}) | {a}, g)
                    p2 = bnorm(comps, pairs, (set(D) - {c}) | {b}, g)
                    for f1 in above[p1]:
                        for f2 in above[p2]:
                            rho = bconsE(f1, f2)
                            cases['b'] += 1
                            if degenerate(rho) or not bleq(psi, rho): fail['b'] += 1
                            if ms_of(rho) & ~(ms[f1] | ms[f2]): unsound += 1
        # (c) split on an atom of the bound that lies in no column type and no constraint
        used = 0
        for x in comps: used |= x
        for x in D: used |= x
        for beta in atoms_of(g & ~used):
            p1 = bnorm(comps, pairs, set(D), g & ~beta)
            p2 = bnorm(comps, pairs, set(D) | {beta}, g)
            assert not degenerate(p1) and not degenerate(p2) and bleq(p1, psi) and bleq(p2, psi)
            for f1 in above[p1]:
                for f2 in above[p2]:
                    if beta & ~f1[3] == 0:
                        cases['c-direct'] += 1
                        if not bleq(psi, f1): fail['c-direct'] += 1
                    else:
                        rho = bconsB(f1, f2, beta)
                        cases['c-consensus'] += 1
                        if degenerate(rho) or not bleq(psi, rho): fail['c-consensus'] += 1
                        if ms_of(rho) & ~(ms[f1] | ms[f2]): unsound += 1
    print(f"atoms={W.m} arity={n} TTCs={len(TT)}: " + ", ".join(f"({k}) {cases[k]} cases, {fail[k]} failures" for k in cases) +
          f"; unsound results {unsound} ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    run(['a'], None, 1)
    run(['a'], None, 2)
    run(['a', 'b'], lambda v: not (v['a'] and v['b']), 1)

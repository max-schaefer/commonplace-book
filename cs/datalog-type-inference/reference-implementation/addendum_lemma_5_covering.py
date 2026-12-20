"""Lemma 5 of the addendum (covering), checked exhaustively on small type algebras.

For every TTC psi, every split of a class type or of a constraint of psi into two parts, and
all TTCs above the two parts, psi is below the consensus that the lemma names, and that
consensus has no model outside its operands.

Expected: 95,364 component-split and 12,650 constraint-split cases, no failures.
"""
import ttc, itertools, time
from ttc import *
from enumeration import all_ttcs, all_models, modelset

def run(syms, h, n):
    ttc.W = World(syms, h) if h else World(syms)
    top = ttc.W.top
    TT = all_ttcs(n)
    models = all_models(n)
    ms = {t: modelset(t, models) for t in TT}
    above = {t: [u for u in TT if leq(t, u)] for t in TT}
    comp_cases = comp_bad = con_cases = con_bad = unsound = 0
    t0 = time.time()
    for psi in TT:
        comps, part, D = psi
        # (1) split the type of a class K
        for rep in sorted(set(part)):
            K = frozenset(i for i in range(n) if part[i] == rep)
            x = comps[rep]
            for r1 in range(1, top + 1):
                if r1 & ~x or r1 == x: continue
                for r2 in range(1, top + 1):
                    if r2 & ~x or r2 == x or (r1 | r2) != x or r2 < r1: continue
                    def repl(r):
                        return norm(tuple(r if i in K else comps[i] for i in range(n)), ppairs(psi), set(D) | {r})
                    p1, p2 = repl(r1), repl(r2)
                    for f1 in above[p1]:
                        S1 = frozenset(c for c in f1[2] if not any(d & ~c == 0 for d in D))
                        for f2 in above[p2]:
                            S2 = frozenset(c for c in f2[2] if not any(d & ~c == 0 for d in D))
                            rho = consJS(f1, f2, K, S1, S2)
                            comp_cases += 1
                            if not leq(psi, rho): comp_bad += 1
                            mr = ms[rho] if rho in ms else modelset(rho, models)
                            if mr & ~(ms[f1] | ms[f2]): unsound += 1
        # (2) split a constraint c of psi
        for c in D:
            for r1 in range(1, top + 1):
                if r1 & ~c or r1 == c: continue
                for r2 in range(1, top + 1):
                    if r2 & ~c or r2 == c or (r1 | r2) != c or r2 < r1: continue
                    def repl(r):
                        return (comps, part, minset((set(D) - {c}) | {r}))
                    p1, p2 = repl(r1), repl(r2)
                    for f1 in above[p1]:
                        for f2 in above[p2]:
                            rho = consE(f1, f2)
                            con_cases += 1
                            if not leq(psi, rho): con_bad += 1
                            mr = ms[rho] if rho in ms else modelset(rho, models)
                            if mr & ~(ms[f1] | ms[f2]): unsound += 1
    print(f"atoms={ttc.W.m} arity={n}: component-split cases {comp_cases} (failures {comp_bad}); "
          f"constraint-split cases {con_cases} (failures {con_bad}); unsound results {unsound}  ({time.time()-t0:.0f}s)", flush=True)

run(['a'], None, 1)
run(['a'], None, 2)
run(['a', 'b'], lambda v: not (v['a'] and v['b']), 1)
run(['a'], None, 3)

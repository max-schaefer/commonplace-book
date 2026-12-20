"""Section 6 of the review: what goes wrong when degenerate TTCs are not excluded.

The output of the paper's Algorithm 1 on the spouse typing is not saturated in the sense of
Definition 9, because degenerate consensus TTCs are not below it, and a degenerate TTC can be
an implicant that is not below the typing.
"""
import ttc
from ttc import *
# spouse typing: {(female, male), (male, female)}, female & male = bottom
ttc.W = World(['f', 'm'], lambda v: not (v['f'] and v['m'])); f, m = ttc.W.sym['f'], ttc.W.sym['m']
T = {mk([f, m]), mk([m, f])}
S = sat(T, 2, 'literal')
viol = []
for t1 in S:
    for t2 in S:
        for J in allJ(2):
            x = consJ(t1, t2, J)
            if not any(leq(x, u) for u in S): viol.append((sorted(j + 1 for j in J), degenerate(x)))
print("Algorithm 1 output has", len(S), "TTCs; consensus TTCs not covered (Def. 9):", len(viol), " all of them degenerate:", all(d for _, d in viol))
# degenerate 'prime implicant'
ttc.W = World(['a']); a = ttc.W.sym['a']; top = ttc.W.top
pi = ((top,), (0,), frozenset({0}))
T = {mk([a])}
print("pi=(T | {bottom}) implicant of {(a)}:", entails({pi}, T, 1), "  pi <: T:", tleq({pi}, T))

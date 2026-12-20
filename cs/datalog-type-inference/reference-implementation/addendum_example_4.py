"""Example 4 of the addendum: the consensus family of (a|b | {a}) and (c), the saturation of
T2 = {(a|b | {a}), (c)}, the fact that both readings of the paper's Definition 7 miss (a|c),
and the agreement with the canonical form of the typing of the formula.
"""
import ttc
from ttc import *
from repaired import *
from pretty import namer, show

ttc.W = World(['a', 'b', 'c']); a, b, c = (ttc.W.sym[k] for k in 'abc'); nm = namer()
T2 = {mk([a | b], C=[a]), mk([c])}
r, st = consensus(mk([a | b], C=[a]), mk([c]))
print("Consensus((a|b | {a}), (c)) =", [show(t, nm) for t in sorted(r, key=repr)])
S, rounds, _ = saturate(T2)
print("sat(T2) =", [show(t, nm) for t in sorted(S, key=repr)], "rounds", rounds)
for mode in ['literal', 'drop']:
    print(f"  earlier reading '{mode}': (a|c) covered? {tleq({mk([a | c])}, sat(T2, 1, mode))}")
S2, _, _ = saturate({mk([a]), mk([b], C=[a]), mk([c])})
print("same canonical form as the typing of the formula:", S == S2)

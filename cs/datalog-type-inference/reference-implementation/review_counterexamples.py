"""The counterexamples of sections 1 and 3 of the review.

1. a(x) against (a&b)(x) | (a&~b)(x): the typings are equivalent, but with Definition 7 as
   printed (mode 'literal') T1 is not below sat(T2).
2, 3. The examples of Fig. 5 and Fig. 4 of the paper: the consensus as printed keeps the
   constraints of both operands, so the containment the figures illustrate is not derived.
4, 5. Reading B (mode 'drop'): the consensus is not monotone, so Lemma 11 fails, and a
   containment is missed.
6. With ||.|| as printed, spouse(x,y) & x = y is not degenerate; with the corrected one it is.

mode 'multi' is the repaired consensus.  Partitions are printed as tuples of class
representatives, columns numbered from 0.
"""
import ttc
from ttc import *

def show(t):
    return f"({', '.join(nm(c) for c in t[0])} | {t[1]} | {{{', '.join(sorted(nm(c) for c in t[2]))}}})"

def nm(x):
    names = {}
    W = ttc.W
    # try to name a mask using a few standard expressions
    S = W.sym
    cands = {'T': W.top, 'F': 0}
    for s in S: cands[s] = S[s]; cands['~'+s] = W.neg(S[s])
    keys = list(S)
    for s in keys:
        for u in keys:
            if s < u:
                cands[f'{s}|{u}'] = S[s] | S[u]; cands[f'{s}&{u}'] = S[s] & S[u]
                cands[f'{s}&~{u}'] = S[s] & W.neg(S[u]); cands[f'~{s}&{u}'] = W.neg(S[s]) & S[u]
    if len(keys) >= 3:
        a, b, c = keys[:3]
        cands[f'{a}|{b}|{c}'] = S[a]|S[b]|S[c]
        cands[f'({a}|{b})&{c}'] = (S[a]|S[b]) & S[c]
        cands[f'({a}&{b})|{c}'] = (S[a]&S[b]) | S[c]
        cands[f'{a}|({b}&{c})'] = S[a] | (S[b]&S[c])
    if len(keys) >= 4:
        a, b, c, d = keys[:4]
        cands[f'{a}|{b}|{c}|{d}'] = S[a]|S[b]|S[c]|S[d]
    for k, v in cands.items():
        if v == x: return k
    return bin(x)

print("=== 1. Literal Def.7: a(x)  vs  (a&b)(x) | (a&~b)(x) ===")
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']; nb = ttc.W.neg(b)
T1 = {mk([a])}; T2 = {mk([a & b]), mk([a & nb])}
print("semantic: [T1]|=[T2]", entails(T1, T2, 1), " [T2]|=[T1]", entails(T2, T1, 1))
for mode in ['literal', 'drop', 'multi']:
    S = sat(T2, 1, mode)
    print(f" mode={mode:8s} sat(T2) = {[show(t) for t in S]}  T1<:sat(T2)? {tleq(T1, S)}")
print(" literal consensus on {1}:", show(consJ(mk([a & b]), mk([a & nb]), frozenset({0}))))

print("\n=== 2. Fig.5 example: T={(a|b,a|b | 1~2)}, T'={(a,a),(b,b)} ===")
for label, h in [("a,b independent", lambda v: True), ("a,b disjoint (as drawn)", lambda v: not (v['a'] and v['b']))]:
    ttc.W = World(['a', 'b'], h); a, b = ttc.W.sym['a'], ttc.W.sym['b']
    T = {mk([a | b, a | b], [(0, 1)])}; Tp = {mk([a, a]), mk([b, b])}
    print(f" [{label}] semantic containment:", entails(T, Tp, 2))
    print("   literal consensus over {1,2}:", show(consJ(mk([a, a]), mk([b, b]), frozenset({0, 1}))))
    for mode in ['literal', 'drop', 'multi']:
        print(f"   mode={mode:8s} T <: sat(T')? {tleq(T, sat(Tp, 2, mode))}")

print("\n=== 3. Fig.4 example: T={(b|c,a)}, T'={(a|b,a),(c|d,a)} ===")
ttc.W = World(['a', 'b', 'c', 'd']); S_ = ttc.W.sym; a, b, c, d = (S_[k] for k in 'abcd')
T = {mk([b | c, a])}; Tp = {mk([a | b, a]), mk([c | d, a])}
print(" semantic containment:", entails(T, Tp, 2))
print(" literal consensus on {1}:", show(consJ(mk([a | b, a]), mk([c | d, a]), frozenset({0}))))
for mode in ['literal', 'drop']:
    print(f"   mode={mode:8s} T <: sat(T')? {tleq(T, sat(Tp, 2, mode))}")

print("\n=== 4. 'drop' reading: monotonicity (Lemma 11) and Theorem 16 ===")
ttc.W = World(['a', 'b', 'c']); S_ = ttc.W.sym; a, b, c = (S_[k] for k in 'abc')
s, sp, t = mk([a]), mk([a | b], C=[a]), mk([c])
print(" s =", show(s), " s' =", show(sp), " s<:s'?", leq(s, sp))
J = frozenset({0})
x, y = consJ(s, t, J, 'drop'), consJ(sp, t, J, 'drop')
print(" s(+)t =", show(x), "  s'(+)t =", show(y), "  monotone?", leq(x, y))
T2 = {mk([a | b], C=[a]), mk([c])}; T1 = {mk([a | c])}
print(" T2 =", [show(u) for u in T2], " T1 =", [show(u) for u in T1])
print(" semantic [T1]|=[T2]:", entails(T1, T2, 1))
for mode in ['literal', 'drop', 'multi']:
    S = sat(T2, 1, mode)
    print(f"   mode={mode:8s} sat(T2)={[show(u) for u in S]}  T1<:sat(T2)? {tleq(T1, S)}  sat equiv T2? {entails(S, T2, 1) and entails(T2, S, 1)}")

print("\n=== 5. formula-level instance for 'drop' reading, both sides saturated ===")
# theta1 = (a(x)&b(x)) | c(x) ;  theta2 = (b(x) & Ey.a(y)) | c(x)
A1 = {mk([a & b]), mk([c])}; A2 = {mk([b], C=[a]), mk([c])}
print(" semantic theta1 |= theta2:", entails(A1, A2, 1))
for mode in ['literal', 'drop', 'multi']:
    S1, S2 = sat(A1, 1, mode), sat(A2, 1, mode)
    print(f"   mode={mode:8s} <theta1> <: sat<theta2>? {tleq(A1, S2)}   sat<theta1> <: sat<theta2>? {tleq(S1, S2)}")

print("\n=== 6. ||.|| as printed: spouse(x,y) & x=y ===")
ttc.W = World(['f', 'm'], lambda v: not (v['f'] and v['m'])); f, m = ttc.W.sym['f'], ttc.W.sym['m']
for fixed in [False, True]:
    sp1, sp2 = mk([f, m], fixed=fixed), mk([m, f], fixed=fixed)
    eq = mk([ttc.W.top, ttc.W.top], [(0, 1)], fixed=fixed)
    r = [meet(sp1, eq, fixed), meet(sp2, eq, fixed)]
    print(f" fixed={fixed}: meets = {[show(u) for u in r]} degenerate? {[degenerate(u) for u in r]}  typing = {[show(u) for u in maxbot(r)]}")

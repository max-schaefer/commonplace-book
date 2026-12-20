"""Examples 1 to 7 of the addendum (section 5), including the containment check of Example 4 at
the level of type programs.  Prints each saturation and confirms that it preserves the
semantics.  E1 to E7 are the example numbers.
"""
import ttc
from ttc import *
from repaired import *
from pretty import namer, show

def report(title, T, extra=None):
    S, rounds, _ = saturate(T)
    nm = namer()
    print(title)
    print("   input:", "; ".join(show(t, nm) for t in sorted(T, key=repr)))
    print(f"   sat ({rounds} round(s)):")
    for t in sorted(S, key=repr): print("      ", show(t, nm))
    n = len(next(iter(T))[0])
    print("   semantics preserved:", entails(S, T, n) and entails(T, S, n))
    return S

# E1
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']; nb = ttc.W.neg(b)
S = report("E1  Quine merge", {mk([a & b]), mk([a & nb])})
print("   (a) <: sat:", tleq({mk([a])}, S))

# E2 Fig. 4, with a,b,c,d pairwise disjoint (as drawn) and independent
for label, h in [("pairwise disjoint", lambda v: sum(v.values()) <= 1), ("independent", None)]:
    ttc.W = World(['a', 'b', 'c', 'd'], h) if h else World(['a', 'b', 'c', 'd'])
    a, b, c, d = (ttc.W.sym[k] for k in 'abcd')
    S = report(f"E2  Fig. 4, a,b,c,d {label}", {mk([a | b, a]), mk([c | d, a])})
    print("   (b|c, a) <: sat:", tleq({mk([b | c, a])}, S))

# E3 Fig. 5
for label, h in [("disjoint", lambda v: not (v['a'] and v['b'])), ("overlapping", None)]:
    ttc.W = World(['a', 'b'], h) if h else World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']
    S = report(f"E3  Fig. 5, a,b {label}", {mk([a, a]), mk([b, b])})
    print("   (a|b, a|b | {{1,2}}) <: sat:", tleq({mk([a | b, a | b], [(0, 1)])}, S))

# E4, E5
ttc.W = World(['a', 'b', 'c']); a, b, c = (ttc.W.sym[k] for k in 'abc'); top = ttc.W.top
S = report("E4  a constraint discharged by the merged column", {mk([a | b], C=[a]), mk([c])})
print("   (a|c) <: sat:", tleq({mk([a | c])}, S))
S = report("E5  multi-valued consensus", {mk([top], C=[a, b]), mk([c])})

# E6 existential consensus, hierarchy a|b -> c
ttc.W = World(['a', 'b', 'c'], lambda v: (not (v['a'] or v['b'])) or v['c']); a, b, c = (ttc.W.sym[k] for k in 'abc')
S = report("E6  existential consensus, H: a|b -> c", {mk([c], C=[a]), mk([c], C=[b])})
print("   (c | id | {a|b}) <: sat:", tleq({mk([c], C=[a | b])}, S))

# E7 spouse
ttc.W = World(['f', 'm'], lambda v: not (v['f'] and v['m'])); f, m = ttc.W.sym['f'], ttc.W.sym['m']; top = ttc.W.top
sp = {mk([f, m]), mk([m, f])}; eq = mk([top, top], [(0, 1)])
print("E7  spouse(x,y) & x=y: meets", [degenerate(meet(t, eq)) for t in sp], "(True = degenerate) -> typing", set(reduce_typing({meet(t, eq) for t in sp})))

# E4 at the level of type programs: theta1 = a(x) | c(x), theta2 = ((a(x)|b(x)) & Ey.a(y)) | c(x)
ttc.W = World(['a', 'b', 'c']); a, b, c = (ttc.W.sym[k] for k in 'abc'); top = ttc.W.top
nm = namer()
T1 = reduce_typing({mk([a]), mk([c])})
left = reduce_typing({mk([a]), mk([b])}); ex = {mk([top], C=[a])}
T2 = reduce_typing({meet(x, y) for x in left for y in ex} | {mk([c])})
print("E4  type programs: <theta1> =", [show(t, nm) for t in T1])
print("    <theta2> =", [show(t, nm) for t in sorted(T2, key=repr)])
S1, _, _ = saturate(T1); S2, _, _ = saturate(T2)
print("    sat<theta1> =", [show(t, nm) for t in S1])
print("    sat<theta2> =", [show(t, nm) for t in sorted(S2, key=repr)])
print("    theta1 |= theta2:", entails(T1, T2, 1), " <theta1> <: sat<theta2>:", tleq(T1, S2), " sat<theta1> <: sat<theta2>:", tleq(S1, S2),
      " converse theta2 |= theta1:", entails(T2, T1, 1), tleq(S2, S1))

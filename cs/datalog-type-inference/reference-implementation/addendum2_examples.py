"""Examples 1 to 8 of the second addendum, in the order and numbering of the document.

Prints the typings, consensus TTCs and saturations that the examples state, and then confirms
what they assert by enumerating abstract models: saturation keeps the models, the containments
hold or fail as stated, and the typings of the programs have the right models.

Expected: the output agrees with the document; every line under 'Exact semantics' reports True
for what the document asserts and False for what it denies.
"""
import bounded, ttc
from bounded import *
from bounded_typing_ops import *
from pretty import namer
from addendum2_hierarchy_as_hypothesis import Setting

def names(T, nm): return sorted(bshow(t, nm) for t in T)

def no_third(t1, t2):
    """Cons without the third form: all J, S, S' and the existential consensus."""
    n = len(t1[0]); res = set()
    for J in allJ(n):
        if not J: continue
        for A in subsets(t1[2]):
            for B in subsets(t2[2]): res.add(bconsJS(t1, t2, J, A, B))
    res.add(bconsE(t1, t2))
    res = {x for x in res if not degenerate(x)}
    return res, len(res)

# ---- Example 1: resolution on "a is inhabited"
ttc.W = World(['a']); W = ttc.W; a = W.sym['a']; nm = namer()
t1 = bmk([], C=[a]); t2 = bmk([], d=W.neg(a))
S, rounds, _ = bsaturate({t1, t2})
print("Example 1")
print("  T =", names({t1, t2}, nm))
print("  (second) (+)^a (first) =", bshow(bconsB(t2, t1, a), nm))
print("  sat(T) =", names(S, nm), "| rounds that change the typing:", rounds)

# ---- Example 2: a containment that needs the third form
ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
t1 = bmk([a], d=W.neg(a) | b); t2 = bmk([c], C=[a & W.neg(b)])
S2, rounds, _ = bsaturate({t1, t2})
print("Example 2")
print("  tau1 =", bshow(t1, nm), " tau2 =", bshow(t2, nm))
print("  Consensus(tau1, tau2) =", names(bconsensus(t1, t2)[0], nm), " Consensus(tau2, tau1) =", names(bconsensus(t2, t1)[0], nm))
print("  tau1 (+)^{a&~b} tau2 =", bshow(bconsB(t1, t2, a & W.neg(b)), nm))
print("  sat =", names(S2, nm), "| rounds that change the typing:", rounds)
S1, _, _ = bsaturate({bmk([a & c])})
print("  <theta1> =", names(S1, nm), "| theta1 |= theta2:", btleq(S1, S2), "| theta2 |= theta1:", btleq(S2, S1))
Sx, _, _ = bsaturate({t1, t2}, no_third)
print("  without the third form: sat =", names(Sx, nm), "| theta1 below it:", btleq(S1, Sx))

# ---- Example 3: the order of the pair
t1 = bmk([a], C=[b]); t2 = bmk([c], d=W.neg(b))
S3, rounds, _ = bsaturate({t1, t2})
print("Example 3")
print("  tau =", bshow(t1, nm), " tau' =", bshow(t2, nm))
print("  Consensus(tau, tau') =", names(bconsensus(t1, t2)[0], nm), " Consensus(tau', tau) =", names(bconsensus(t2, t1)[0], nm))
print("  tau' (+)^b tau =", bshow(bconsB(t2, t1, b), nm), "| equals (a & (b | c)):", bconsB(t2, t1, b) == bmk([a & (b | c)]))
print("  sat =", names(S3, nm), "| rounds that change the typing:", rounds)

# ---- Example 4: the first form under a bound
t1 = bmk([a | b]); t2 = bmk([c], d=W.neg(b))
S4, rounds, _ = bsaturate({t1, t2})
J = frozenset({0})
D1 = bdischarge(t1, t2, J, t1[0][0] & t2[3]); D2 = bdischarge(t2, t1, J, t2[0][0] & t1[3])
print("Example 4")
print("  tau =", bshow(t1, nm), " tau' =", bshow(t2, nm))
print("  Discharge for tau :", [(sorted(nm.get(x, bin(x)) for x in S), nm.get(Y, bin(Y))) for S, Y in D1.items()])
print("  Discharge for tau':", [(sorted(nm.get(x, bin(x)) for x in S), nm.get(Y, bin(Y))) for S, Y in D2.items()])
(S_, Y_), = D1.items(); (Sp_, Yp_), = D2.items()
rho = bconsJS(t1, t2, J, S_, Sp_)
print("  consensus over J = {1}:", bshow(rho, nm), "| equals ((a|c)&~b | id | . | ~b):", rho == bmk([(a | c) & W.neg(b)], d=W.neg(b)),
      "| above tau':", bleq(t2, rho))
print("  Consensus(tau, tau') =", names(bconsensus(t1, t2)[0], nm))
print("  sat =", names(S4, nm), "| rounds that change the typing:", rounds)

# ---- Example 5: a universal quantifier with a free variable (column of x only, and with a column for y)
for n, label in ((1, "column of x only"), (2, "columns of x and y")):
    X = 0
    if n == 1:
        ex = breduce({bmk([W.neg(c)], C=[a])})                       # ex y.(a(y) & ~c(x)) over x
    else:
        ex = bforget(btmeet(blit(2, 1, a), blit(2, 0, W.neg(c))), 1)  # the same with a column for y
    exs = bsaturate(ex)[0]
    alt = set()
    for (t, p, C, d) in identity_part(exs):
        for k in range(n): alt.add(bmk([W.neg(t[k]) if j == k else W.top for j in range(n)]))
        for x in C: alt.add(bmk([W.top] * n, d=W.neg(x)))
        alt.add(bmk([W.top] * n, C=[W.neg(d)]))
    neg = bsaturate(bcompl(identity_part(exs), n))[0]
    direct = bsaturate(btjoin(ball(n, W.neg(a)), blit(n, X, c)))[0]
    print(f"Example 5 ({label})")
    print("  typing of ex y.(a(y) & ~c(x)):", names(exs, nm))
    print("  alternatives of Compl before reduction:", sorted(bshow(t, nm) + (" [degenerate]" if degenerate(t) else "") for t in alt))
    print("  typing of the negation:", names(neg, nm), "| equals the typing of (all ~a) | c(x):", neg == direct)

# ---- Example 6: rounds
print("Example 6")
for syms, h in ((['a'], None), (['a', 'b'], lambda v: not (v['a'] and v['b'])), (['a', 'b'], None),
                (['a', 'b', 'c'], lambda v: sum(v.values()) <= 1 or (v['a'] and v['b'] and not v['c']))):
    ttc.W = World(syms, h) if h else World(syms); W = ttc.W
    T = {bnorm((), [], set(atoms_of(A)), A) for A in range(1, W.top + 1)}
    S, rounds, built = bsaturate(T)
    E = excluded(T); top = bnorm((), [], set(), W.top)
    print(f"  N={W.m}: {len(T)} TTCs, sat is the greatest TTC: {S == frozenset({top})}, rounds that change the typing: {rounds}, "
          f"E has {bin(E).count('1')} atoms, W_E = {max(bweight(p, E) for p in S)}")

# ---- Example 7: the schema
ttc.W = World(['a', 'b']); W = ttc.W; a, b = W.sym['a'], W.sym['b']; nm = namer()
def sigma(n): return btjoin(ball(n, W.neg(a) & W.neg(b)), breduce({bmk([W.top] * n, C=[a, b])}))
th1 = blit(1, 0, a); th2 = breduce({bmk([W.top], C=[b])}); S2 = bsaturate(th2)[0]
lhs = btmeet(th1, sigma(1))
print("Example 7")
print("  typing of Sigma_S (nullary, not saturated):", names(sigma(0), nm), "| saturated:", names(bsaturate(sigma(0))[0], nm))
print("  typing of a(x) & Sigma_S:", names(lhs, nm), "| typing of ex y.b(y):", names(S2, nm))
print("  a(x) |= ex y.b(y) under H alone:", btleq(th1, S2), "| with Sigma_S:", btleq(lhs, S2))
neg = bsaturate(bcompl(identity_part(S2), 1))[0]
th = btmeet(th1, neg)
print("  typing of ~ex y.b(y):", names(neg, nm), "| of a(x) & ~ex y.b(y):", names(th, nm), "| with Sigma_S conjoined:", names(btmeet(th, sigma(1)), nm))

# ---- Example 8: a hypothesis that is not a hierarchy
P = Setting(['a', 'b', 'c'], lambda v: not v['b'] or v['c'])       # the hierarchy 'every b is a c' of the second case
ttc.W = P.free; W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
def gamma(n): return bsaturate(btjoin(ball(n, W.neg(a)), ball(n, W.neg(b) | c)))[0]   # (all ~a) | (all (~b | c))
G0 = gamma(0); D = 0
for g in G0: D |= g[3]
th1 = bsaturate(breduce({bmk([b], C=[a])}))[0]; S2 = bsaturate(blit(1, 0, c))[0]      # b(x) & ex y.a(y), and c(x)
lhs = btmeet(gamma(1), th1)
ttc.W = P.mod; WH = ttc.W
mod = bsaturate(breduce({bmk([WH.sym['b']], C=[WH.sym['a']])}))[0]                    # theta1 modulo that hierarchy
ttc.W = P.free
print("Example 8")
print("  typing of Gamma (nullary):", names(G0, nm), "| saturated:", bsaturate(G0)[0] == G0,
      "| the join of the bounds of its cases is ~(a & b & ~c):", D == W.neg(a & b & W.neg(c)))
print("  typing of theta1:", names(th1, nm), "| typing of Gamma & theta1:", names(lhs, nm), "| saturated:", bsaturate(lhs)[0] == lhs,
      "| equals the typing of theta1 modulo the hierarchy of the second case:", P.as_free(mod) == lhs)
print("  theta1 |= theta2 under Gamma:", btleq(lhs, S2), "| with no hypothesis:", btleq(th1, S2),
      "| under the hierarchy (all D) alone:", btleq(btmeet(ball(1, D), th1), S2))

# ---- exact-semantics confirmation of what the examples assert (enumeration of abstract models)
print("Exact semantics")
ttc.W = World(['a']); W = ttc.W; a = W.sym['a']
M = all_models(0); T = {bmk([], C=[a]), bmk([], d=W.neg(a))}
print("  Example 1: [T] is valid:", models_of(T, M) == (1 << len(M)) - 1, "| models:", len(M))
ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); M = all_models(1)
def same(T): return models_of(bsaturate(T)[0], M) == models_of(T, M)
T2 = {bmk([a], d=W.neg(a) | b), bmk([c], C=[a & W.neg(b)])}; th1 = {bmk([a & c])}
m1, m2 = models_of(th1, M), models_of(T2, M)
print("  Example 2: saturation keeps the models:", same(T2), "| theta1 |= theta2:", m1 & ~m2 == 0, "| theta2 |= theta1:", m2 & ~m1 == 0,
      "| models:", len(M))
T3 = {bmk([a], C=[b]), bmk([c], d=W.neg(b))}
print("  Example 3: saturation keeps the models:", same(T3), "| (a & (b | c)) is an implicant:",
      models_of({bmk([a & (b | c)])}, M) & ~models_of(T3, M) == 0)
T4 = {bmk([a | b]), bmk([c], d=W.neg(b))}
print("  Example 4: saturation keeps the models:", same(T4))
# Example 5: all y.(a(y) -> c(x)) on abstract models (alpha, e, A): every atom of A outside a, or alpha_1 in c
want = 0
for k, (alpha, e, A) in enumerate(M):
    if A & a == 0 or (c >> alpha[0]) & 1: want |= 1 << k
neg = bsaturate(bcompl(identity_part(bsaturate(breduce({bmk([W.neg(c)], C=[a])}))[0]), 1))[0]
print("  Example 5: the typing of the negation has exactly the models of all y.(a(y) -> c(x)):", models_of(neg, M) == want)
ttc.W = World(['a', 'b']); W = ttc.W; a, b = W.sym['a'], W.sym['b']; M = all_models(1)
# Example 7: models of S restricted to type symbols are those with a and b both inhabited or both empty
sig = 0
for k, (alpha, e, A) in enumerate(M):
    if (A & a == 0) == (A & b == 0): sig |= 1 << k
def sigma(n): return btjoin(ball(n, W.neg(a) & W.neg(b)), breduce({bmk([W.top] * n, C=[a, b])}))
ax = models_of(blit(1, 0, a), M); exb = models_of({bmk([W.top], C=[b])}, M)
print("  Example 7: the typing of Sigma_S has the right models:", models_of(sigma(1), M) == sig,
      "| a(x) |= ex y.b(y) under H:", ax & ~exb == 0, "| under H and Sigma_S:", ax & sig & ~exb == 0,
      "| a(x) & ~ex y.b(y) satisfiable under H:", ax & ~exb != 0, "| with Sigma_S:", ax & ~exb & sig != 0)
ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); M = all_models(1)
# Example 8: Gamma holds iff no a is inhabited or every inhabited atom lies in ~b | c
hyp = m1 = m2 = hier = 0; D = W.neg(a & b & W.neg(c))
for k, (alpha, e, A) in enumerate(M):
    if A & a == 0 or A & ~(W.neg(b) | c) == 0: hyp |= 1 << k
    if (b >> alpha[0]) & 1 and A & a: m1 |= 1 << k               # b(x) & ex y.a(y)
    if (c >> alpha[0]) & 1: m2 |= 1 << k                         # c(x)
    if A & ~D == 0: hier |= 1 << k                               # the hierarchy all D
G1 = bsaturate(btjoin(ball(1, W.neg(a)), ball(1, W.neg(b) | c)))[0]
lhs = btmeet(G1, bsaturate(breduce({bmk([b], C=[a])}))[0])
print("  Example 8: the typing of Gamma has the right models:", models_of(G1, M) == hyp,
      "| so has the typing of Gamma & theta1:", models_of(lhs, M) == hyp & m1,
      "| theta1 |= theta2 under Gamma:", hyp & m1 & ~m2 == 0, "| with no hypothesis:", m1 & ~m2 == 0,
      "| under the hierarchy (all D) alone:", hier & m1 & ~m2 == 0, "| models:", len(M))

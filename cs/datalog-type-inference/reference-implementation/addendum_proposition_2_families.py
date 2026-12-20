"""The lower-bound families of Proposition 2 of the addendum.

(a) T_k saturates to the 2^N - 2 TTCs (s, not s): 2, 14 and 254 for k = 1, 2, 3.  The product
    of two copies at arity 4 gives (2^N - 2)^2 = 4 for k = 1.
(b) The Boolean family with m + 1 TTCs has all 2^m expected prime implicants.
(c) m nullary TTCs with two constraints each saturate to one TTC with 2^m constraints.
"""
import ttc, time, sys
from ttc import *
from repaired import *

def fam_a(k):
    syms = [f"u{j}" for j in range(k)]
    ttc.W = World(syms); W = ttc.W
    T = set()
    for s in syms:
        u = W.sym[s]; nu = W.neg(u)
        T.add(mk([nu, u])); T.add(mk([u, nu]))
    return T

for k in (1, 2, 3):
    T = fam_a(k); t0 = time.time()
    S, rounds, _ = saturate(T)
    N = ttc.W.m
    ok = all(t[1] == (0, 1) and t[0][1] == ttc.W.neg(t[0][0]) and t[2] == minset({t[0][0], t[0][1]}) for t in S)
    print(f"(a) k={k}: N={N} input TTCs={len(T)} |sat|={len(S)} expected 2^N-2={2**N-2} all of the form (s, not s)={ok} rounds={rounds} ({time.time()-t0:.1f}s)", flush=True)

# product family: two independent copies at arity 4, k = 1
ttc.W = World(['u']); W = ttc.W; u = W.sym['u']; nu = W.neg(u); top = W.top
A = {mk([nu, u, top, top]), mk([u, nu, top, top])}
B = {mk([top, top, nu, u]), mk([top, top, u, nu])}
T = maxbot({meet(x, y) for x in A for y in B})
S, rounds, _ = saturate(T)
print(f"product family k=1, arity 4: input {len(T)} TTCs, |sat|={len(S)}, expected (2^N-2)^2={(2**W.m-2)**2}, rounds={rounds}")

# (b) Boolean family: m+1 TTCs at arity 2m over one type symbol, at least 2^m primes
for m in (1, 2, 3):
    ttc.W = World(['u']); W = ttc.W; u = W.sym['u']; nu = W.neg(u); top = W.top
    T = set()
    for i in range(m):
        comps = [top] * (2 * m); comps[i] = u; comps[m + i] = u
        T.add(mk(comps))
    T.add(mk([nu] * m + [top] * m))
    t0 = time.time()
    S, rounds, _ = saturate(T)
    target = 0
    for mask in range(2 ** m):
        comps = [top] * (2 * m)
        for i in range(m):
            if mask >> i & 1: comps[m + i] = u
            else: comps[i] = nu
        target += mk(comps) in S
    print(f"(b) m={m}: arity {2*m}, input {len(T)} TTCs, |sat|={len(S)}, of which the 2^m={2**m} expected terms: {target}, rounds={rounds} ({time.time()-t0:.1f}s)", flush=True)

# (c) nullary family: m TTCs with two constraints each, 2m symbols; saturation = one TTC with 2^m constraints
for m in (1, 2, 3):
    syms = [f"a{i}" for i in range(m)] + [f"b{i}" for i in range(m)]
    ttc.W = World(syms); W = ttc.W
    T = {mk([], C=[W.sym[f"a{i}"], W.sym[f"b{i}"]]) for i in range(m)}
    S, rounds, _ = saturate(T)
    print(f"(c) m={m}: input {len(T)} nullary TTCs, |sat|={len(S)}, constraints in it: {[len(t[2]) for t in S]}, rounds={rounds}")

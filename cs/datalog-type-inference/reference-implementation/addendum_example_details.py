"""Numbers quoted in sections 5 and 6 of the addendum: the saturation trace of Example 4, the
consensus family of Example 5, the table of Example 9 (|sat(T_k)|, rounds and W(T_k) for
k = 1, 2, 3), and the numbers of abstract models and shapes against their bounds.
"""
import ttc, itertools
from ttc import *
from repaired import *
from pretty import namer, show

# Example: theta2 = ((a(x) | b(x)) & Ey.a(y)) | c(x), saturation trace
ttc.W = World(['a', 'b', 'c']); a, b, c = (ttc.W.sym[k] for k in 'abc'); top = ttc.W.top
nm = namer()
T2 = reduce_typing({mk([a]), mk([b], C=[a]), mk([c])})
trace = []
S, rounds, _ = saturate(T2, trace=trace)
print("unsaturated <theta2>:", [show(t, nm) for t in sorted(T2, key=repr)])
for i, T in enumerate(trace): print(f"  after round {i+1}:", [show(t, nm) for t in sorted(T, key=repr)])
print("  rounds that changed the typing:", rounds, " weights of the primes:", [weight(t) for t in S])
r, st = consensus(mk([a]), mk([b], C=[a]))
print("  Consensus((a),(b|{a,b})) =", [show(t, nm) for t in r])
r, st = consensus(mk([b], C=[a]), mk([c]))
print("  Consensus((b|{a,b}),(c)) =", [show(t, nm) for t in sorted(r, key=repr)])
r, st = consensus(mk([a]), mk([c]))
print("  Consensus((a),(c)) =", [show(t, nm) for t in r])

# Example 5 details
r, st = consensus(mk([top], C=[a, b]), mk([c]))
print("Consensus((T|{a,b}),(c)) =", [show(t, nm) for t in sorted(r, key=repr)], "computed:", st)

# family (a): weights and rounds
for k in (1, 2, 3):
    syms = [f"u{j}" for j in range(k)]
    ttc.W = World(syms); W = ttc.W
    T = set()
    for s in syms:
        u = W.sym[s]; nu = W.neg(u)
        T.add(mk([nu, u])); T.add(mk([u, nu]))
    S, rounds, work = saturate(T)
    print(f"family T_k, k={k}: |T|={len(T)}, |sat|={len(S)}, rounds={rounds}, W=max weight={max(weight(t) for t in S)}, consensus computed={work}")

# number of abstract models, shapes for small parameters (sanity for the formulas)
def bell(n):
    return len(list(setparts(n)))
for (N, n) in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 2)):
    ms = 0
    for alpha in itertools.product(range(N), repeat=n):
        for e in setparts(n):
            if any(alpha[e[i]] != alpha[i] for i in range(n)): continue
            used = len(set(alpha)); ms += 2 ** (N - used)
    shapes = sum((2 ** N - 1) ** len(set(p)) for p in setparts(n))
    print(f"N={N} n={n}: abstract models={ms} (bound {bell(n) * N**n * 2**N}), shapes={shapes} (bound {bell(n) * 2**(N*n)})")

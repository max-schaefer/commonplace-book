"""Example 6 and Theorem 2(c) of the second addendum.

(1) The family of all 2^N - 1 nullary TTCs 'exactly the atoms in A are inhabited' saturates to
    the greatest TTC.  The script prints the number of rounds that change the typing and the
    bound W_E.
(2) For every typing in four families, the prime implicants found by brute force have pairwise
    distinct shapes, and their bounds contain every atom outside E(T).

Expected: (1) for N = 2, 3, 4, 5 the rounds are 1, 2, 3, 4 and W_E is 3, 5, 6, 8; (2) 4,018
typings, none with two prime implicants of one shape or with a bound that misses an atom
outside E.
"""
import itertools, random, time
import bounded, ttc
from bounded import *

def maxb(S):
    S = [t for t in set(S) if not degenerate(t)]
    return frozenset(t for t in S if not any(u != t and bleq(t, u) for u in S))

if __name__ == "__main__":
    print("(1) all 2^N - 1 nullary TTCs 'exactly the atoms in A are inhabited'")
    for syms, h in ((['a'], None), (['a', 'b'], lambda v: not (v['a'] and v['b'])), (['a', 'b'], None),
                    (['a', 'b', 'c'], lambda v: sum(v.values()) <= 1 or (v['a'] and v['b'] and not v['c']))):
        ttc.W = World(syms, h) if h else World(syms); W = ttc.W
        T = set()
        for A in range(1, W.top + 1):
            T.add(bnorm((), [], set(atoms_of(A)), A))
        t0 = time.time()
        S, rounds, built = bsaturate(T)
        E = excluded(T)
        wmax = max(bweight(p, E) for p in S)
        top = bnorm((), [], set(), W.top)
        extra = ""
        if W.m <= 4:
            Sf, roundsf, builtf = bsaturate(T, bconsensus_full)
            extra = f"; full family: rounds {roundsf}, same result {Sf == S}"
        print(f"  N={W.m}: {len(T)} TTCs -> sat is the top TTC: {S == frozenset({top})}, rounds that change T: {rounds}, "
              f"W_E = {wmax}, built {built}{extra} ({time.time()-t0:.1f}s)", flush=True)

    print("(2) prime implicants by brute force: shapes and bounds")
    for syms, h, n, k, trials in ((['a'], None, 1, 3, None), (['a'], None, 2, 2, None),
                                  (['a', 'b'], lambda v: not (v['a'] and v['b']), 1, 2, None),
                                  (['a', 'b'], lambda v: not (v['a'] and v['b']), 2, 3, 300)):
        ttc.W = World(syms, h) if h else World(syms); top = ttc.W.top
        TT = all_bttcs(n); models = all_models(n); ms = {t: modelset(t, models) for t in TT}
        rnd = random.Random(5)
        typings = set()
        if trials is None:
            for j in range(1, k + 1):
                for comb in itertools.combinations(TT, j): typings.add(maxb(comb))
        else:
            for _ in range(trials): typings.add(maxb(rnd.sample(TT, k)))
        dup = lowb = 0
        for T in typings:
            u = 0
            for t in T: u |= ms[t]
            impl = [p for p in TT if ms[p] & ~u == 0]
            primes = [p for p in impl if not any(q != p and bleq(p, q) for q in impl)]
            if len({shape(p) for p in primes}) != len(primes): dup += 1
            E = excluded(T)
            if any((top & ~E) & ~p[3] for p in primes): lowb += 1
        print(f"  atoms={ttc.W.m} arity={n}: typings={len(typings)}, with two primes of one shape: {dup}, "
              f"with a prime whose bound misses an atom outside E: {lowb}")

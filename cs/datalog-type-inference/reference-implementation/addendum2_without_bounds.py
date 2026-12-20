"""On TTCs without bounds, the second addendum's algorithm is that of the first addendum.

For random pairs of TTCs of ttc.py, lifted to bounded TTCs with the bound top, Algorithm 1 of
the second addendum (bounded.bconsensus) returns the family that Algorithm 1 of the first
addendum (repaired.consensus) returns.  It also builds as many consensus TTCs, up to the
existential consensus, which only bounded.bconsensus counts.  For random typings, the two
saturations pass through the same typings round by round.

Expected: 5,100 pairs with no differing family, and 1,020 typings with no differing
saturation, number of rounds or trace.
"""
import random
import bounded, ttc
from bounded import bconsensus, bsaturate
import repaired, randgen

def lift(t): return (t[0], t[1], t[2], ttc.W.top)
def liftset(T): return frozenset(lift(t) for t in T)

if __name__ == "__main__":
    random.seed(33)
    pairs = diff = built_diff = typings = sat_diff = round_diff = trace_diff = 0
    for syms, h, arities, trials in ((['a'], None, [0, 1, 2, 3], 1500),
                                     (['a', 'b'], lambda v: not (v['a'] and v['b']), [1, 2, 3], 1500),
                                     (['a', 'b'], None, [1, 2, 3], 1500),
                                     (['a', 'b', 'c'], lambda v: not (v['a'] and v['c']), [1, 2], 600)):
        ttc.W = ttc.World(syms, h) if h else ttc.World(syms)
        for _ in range(trials):
            n = random.choice(arities)
            t1, t2 = randgen.rand_ttc(n, maxC=3), randgen.rand_ttc(n, maxC=3)
            if ttc.degenerate(t1) or ttc.degenerate(t2): continue
            pairs += 1
            r1, b1 = repaired.consensus(t1, t2)
            r2, b2 = bconsensus(lift(t1), lift(t2))
            # bconsensus counts the existential consensus in `built`, repaired.consensus does not
            diff += liftset(r1) != frozenset(r2)
            built_diff += (b2 - b1) not in (0, 1)
        for _ in range(trials // 5):
            n = random.choice(arities)
            T = [t for t in (randgen.rand_ttc(n, maxC=2) for _ in range(random.randrange(1, 4))) if not ttc.degenerate(t)]
            if not T: continue
            typings += 1
            tr1, tr2 = [], []
            S1, rounds1, _ = repaired.saturate(T, trace=tr1)
            S2, rounds2, _ = bsaturate(liftset(T), trace=tr2)
            sat_diff += liftset(S1) != S2
            round_diff += rounds1 != rounds2
            trace_diff += [liftset(x) for x in tr1] != tr2
    print(f"pairs of TTCs without bounds: {pairs}; consensus families that differ: {diff}; "
          f"pairs where the numbers of TTCs built differ by more than the existential consensus: {built_diff}")
    print(f"typings without bounds: {typings}; saturations that differ: {sat_diff}; different numbers of rounds: {round_diff}; "
          f"different traces: {trace_diff}")

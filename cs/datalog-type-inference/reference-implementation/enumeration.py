"""Exhaustive enumeration of TTCs and abstract models over the current world.  Only feasible
for very small type algebras and arities."""
import ttc, itertools
from ttc import *

def antichains(masks):
    """All non-empty antichains of the given propositions."""
    out = []
    masks = list(masks)
    for r in range(1, len(masks) + 1):
        for S in itertools.combinations(masks, r):
            if all(not (x != y and x & ~y == 0) for x in S for y in S):
                out.append(frozenset(S))
    return out

def all_ttcs(n):
    """All non-degenerate n-ary TTCs in normal form."""
    W = ttc.W
    nz = range(1, W.top + 1)
    ACs = antichains(nz)
    res = []
    for part in setparts(n):
        reps = sorted(set(part))
        for vals in itertools.product(nz, repeat=len(reps)):
            comps = tuple(vals[reps.index(part[i])] for i in range(n))
            for C in ACs:
                if all(any(c & ~comps[k] == 0 for c in C) for k in range(n)):
                    t = (comps, part, C)
                    assert norm(comps, [(i, part[i]) for i in range(n)], C) == t
                    res.append(t)
    return res

def all_models(n):
    """All abstract models (alpha, e, A) of arity n: the atom of each variable, the equality
    pattern, and the set of inhabited atoms as a bit mask."""
    W = ttc.W
    ms = []
    for alpha in itertools.product(range(W.m), repeat=n):
        base = 0
        for a in alpha: base |= 1 << a
        for e in setparts(n):
            if any(alpha[e[i]] != alpha[i] for i in range(n)): continue
            for A in range(1, 1 << W.m):
                if A & base == base: ms.append((alpha, e, A))
    return ms

def modelset(t, models):
    """The set of models of the TTC t, as a bit mask over the list `models`."""
    b = 0
    for k, (alpha, e, A) in enumerate(models):
        if satisfies(t, alpha, e, A): b |= 1 << k
    return b

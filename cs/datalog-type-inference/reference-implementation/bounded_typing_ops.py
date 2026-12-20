"""Operations on bounded typings: those of typing_ops.py with the bound carried along, and the
two that the second addendum adds, the typing of an emptiness atom and the complement.

type_programs.py builds the typing algorithm of Section 4 of the second addendum from them.
"""
import bounded, ttc
from bounded import *

def binst(R, args, n):
    """inst(R; args): the n-ary typing of r(x_args[0], ..., x_args[m-1]) for an m-ary typing R
    of r.  Indices may repeat."""
    out = set()
    for (s, q, D, d) in R:
        comps = [ttc.W.top] * n
        for l, j in enumerate(args): comps[j] &= s[l]
        pairs = [(args[l], args[q[l]]) for l in range(len(args))]
        out.add(bnorm(tuple(comps), pairs, D, d))
    return breduce(out)

def bforget(T, i):
    """The typing of exists x_i. [T]; column i stays and becomes unconstrained."""
    out = set()
    for (t, p, C, d) in T:
        n = len(t)
        cls = [j for j in range(n) if p[j] == p[i] and j != i]
        pairs = [(j, p[j]) for j in range(n) if p[j] != p[i]] + [(j, cls[0]) for j in cls]
        comps = tuple(ttc.W.top if j == i else t[j] for j in range(n))
        out.add(bnorm(comps, pairs, set(C) | {t[i]}, d))
    return breduce(out)

def bproj(T, cols, n):
    """proj_cols(T) for an n-ary typing T: forget the other columns, delete them, and arrange
    the rest in the order of cols."""
    for i in range(n):
        if i not in cols: T = bforget(T, i)
    out = set()
    for (t, p, C, d) in T:
        comps = tuple(t[c] for c in cols)
        pairs = [(a, b) for a in range(len(cols)) for b in range(len(cols)) if p[cols[a]] == p[cols[b]]]
        out.add(bnorm(comps, pairs, set(C), d))
    return breduce(out)

def btmeet(T1, T2):
    """The typing of a conjunction."""
    return breduce({bmeet(x, y) for x in T1 for y in T2})

def btjoin(T1, T2):
    """The typing of a disjunction."""
    return breduce(set(T1) | set(T2))

def btop(n):
    """The n-ary typing that consists of the greatest TTC."""
    return breduce({bmk([ttc.W.top] * n)})

def blit(n, i, t):
    """The typing of the type literal t(x_i)."""
    return breduce({bmk([t if j == i else ttc.W.top for j in range(n)])})

def beq(n, i, j):
    """The typing of x_i = x_j."""
    return breduce({bmk([ttc.W.top] * n, [(i, j)])})

def ball(n, t):
    """The typing of the emptiness atom 'every individual satisfies t'."""
    return breduce({bmk([ttc.W.top] * n, d=t)})

def bcompl(T, n):
    """Compl(T): the complement of a typing all of whose members have the identity partition."""
    W = ttc.W; top = W.top
    out = btop(n)
    for (t, p, C, d) in T:
        assert all(p[i] == i for i in range(n)), "complement needs identity partitions"
        alt = set()
        for k in range(n):
            alt.add(bmk([W.neg(t[k]) if j == k else top for j in range(n)]))   # x_k violates its column type
        for c in C:
            alt.add(bmk([top] * n, d=W.neg(c)))                                 # c is empty
        alt.add(bmk([top] * n, C=[W.neg(d)]))                                   # some individual lies outside d
        out = btmeet(out, breduce(alt))
    return out

def identity_part(T):
    """The members of T with the identity partition."""
    return frozenset(t for t in T if all(t[1][i] == i for i in range(len(t[0]))))

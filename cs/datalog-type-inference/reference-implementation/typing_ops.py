"""Operations on typings that Algorithm 3 of the addendum is built from.

Algorithm 3 itself, the recursion over the syntax of a type program, is not implemented here.
The example scripts of the addendum apply these operations by hand; type_programs.py has the
recursion for the bounded typings of the second addendum.
"""
import ttc
from ttc import *
from repaired import *

def inst(R, args, n):
    """inst(R; args): the n-ary typing of r(x_args[0], ..., x_args[m-1]) for an m-ary typing R
    of r.  Indices may repeat."""
    out = set()
    for (s, q, D) in R:
        comps = [ttc.W.top] * n
        for l, j in enumerate(args): comps[j] &= s[l]
        pairs = [(args[l], args[q[l]]) for l in range(len(args))]
        out.add(norm(tuple(comps), pairs, D))
    return reduce_typing(out)

def forget(T, i):
    """forget_i(T): the typing of exists x_i. [T].  Column i stays, with type top."""
    out = set()
    for (t, p, C) in T:
        n = len(t)
        cls = [j for j in range(n) if p[j] == p[i] and j != i]
        pairs = [(j, p[j]) for j in range(n) if p[j] != p[i]] + [(j, cls[0]) for j in cls]
        comps = tuple(ttc.W.top if j == i else t[j] for j in range(n))
        out.add(norm(comps, pairs, set(C) | {t[i]}))
    return reduce_typing(out)

def drop(T, i):
    """Forget column i and delete it."""
    out = set()
    for (t, p, C) in forget(T, i):
        n = len(t)
        keep = [j for j in range(n) if j != i]
        ren = {j: k for k, j in enumerate(keep)}
        pairs = [(ren[j], ren[p[j]]) for j in keep]
        out.add(norm(tuple(t[j] for j in keep), pairs, C))
    return reduce_typing(out)

def tmeet(T1, T2):
    """The typing of a conjunction."""
    return reduce_typing({meet(x, y) for x in T1 for y in T2})

def tjoin(T1, T2):
    """The typing of a disjunction."""
    return reduce_typing(set(T1) | set(T2))

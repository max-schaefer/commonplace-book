"""Algorithms 3 and 4 of the paper as printed, with switches for the three corrections that
section 2 of the review discusses.

    base_fix   the base case of Algorithm 4 is i = n + 1 instead of i = n
    rule3      apply the pruning rule that rests on Lemma 17(3); it is on in the paper
    lr_fix     maintain l and r over the whole class that joins J, not only over column i

The consensus is Definition 7 as printed (ttc.consJ with mode 'literal').
"""
import ttc
from ttc import *

def part_class(u, i):
    """PART(u, i): the class of column i (0-based) in the TTC u."""
    return {k for k in range(len(u[0])) if u[1][k] == u[1][i]}

def alg4(n, u, t1, l, t2, r, J, i, base_fix, rule3, lr_fix):
    """Algorithm 4.  i is 1-based as in the paper."""
    if l == 0 or r == 0: return set()
    if (i == n + 1) if base_fix else (i == n):
        if l & ~r == 0 or r & ~l == 0: return set()
        return {consJ(t1, t2, frozenset(J))}
    S = alg4(n, u, t1, l, t2, r, J, i + 1, base_fix, rule3, lr_fix)
    k = i - 1
    if k in J or (rule3 and l & ~t1[0][k] == 0 and r & ~t2[0][k] == 0): return S
    cls = part_class(u, k)
    if lr_fix:
        for q in cls: l &= t1[0][q]; r &= t2[0][q]
    else:
        l &= t1[0][k]; r &= t2[0][k]
    J = set(J) | cls
    S = maxbot(S | alg4(n, u, t1, l, t2, r, J, i + 1, base_fix, rule3, lr_fix))
    return set(S)

def alg3(n, t1, t2, base_fix=False, rule3=True, lr_fix=False):
    """Algorithm 3: the consensus TTCs of t1 and t2 that the paper's saturation would add."""
    u = meet(t1, t2)
    N = set(); l = r = ttc.W.top
    for i in range(n):
        if u[0][i] == 0:
            N.add(i); l &= t1[0][i]; r &= t2[0][i]
    S = alg4(n, u, t1, l, t2, r, N, 1, base_fix, rule3, lr_fix)
    if not N: S = maxbot(set(S) | {consE(t1, t2)})
    return set(S)

def lost(n, t1, t2, **kw):
    """The column sets J (1-based) whose consensus is useful, that is neither degenerate nor
    below an operand, but is not below any TTC that Algorithm 3 returns."""
    S = alg3(n, t1, t2, **kw)
    out = []
    for J in allJ(n):
        x = consJ(t1, t2, J)
        if degenerate(x) or leq(x, t1) or leq(x, t2): continue
        if not any(leq(x, y) for y in S): out.append(set(j + 1 for j in J))
    return out

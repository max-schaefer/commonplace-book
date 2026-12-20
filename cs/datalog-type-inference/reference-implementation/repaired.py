"""The repaired saturation: Algorithms 1 and 2 of the addendum.

    reduce_typing   Reduce (addendum, section 3.2)
    discharge       Discharge (Algorithm 1)
    consensus       Consensus (Algorithm 1): the pruned consensus family Cons°
    saturate        Saturate (Algorithm 2): returns the prime implicants (Theorem 2)
    weight          the weight of Definition 4, which bounds the number of rounds

consensus_all_J and saturate_all_J are a second, less pruned variant that the checks use to
cross-check the first.  It lets J range over all non-empty sets of columns and applies only
parts (a) and (b) of Lemma 8, that is, the discharge sets.  Both variants compute the same
saturation.

TTCs and the primitives (norm, leq, consJS, consE, ...) come from ttc.py.
"""
import ttc, itertools
from ttc import *


# ---------- Reduce ----------

def shape(t): return (t[0], t[1])

def merge_same_shape(group):
    """Merge TTCs of one shape into one: its constraints are the minimal disjunctions of one
    constraint from each member.  This is an iterated existential consensus."""
    comps, part = group[0][0], group[0][1]
    C = group[0][2]
    for t in group[1:]:
        C = minset({c | d for c in C for d in t[2]})
    return (comps, part, minset(C))

def reduce_typing(X):
    """Reduce(X): drop the degenerate TTCs, merge the TTCs of each shape, keep the maximal ones."""
    groups = {}
    for t in X:
        if not degenerate(t): groups.setdefault(shape(t), set()).add(t)
    merged = [merge_same_shape(sorted(g, key=repr)) for g in groups.values()]
    return frozenset(t for t in merged if not any(u != t and leq(t, u) for u in merged))


# ---------- Algorithm 1: the consensus family of a pair ----------

def discharge(t, tp, J, L):
    """Discharge(t, tp, J, L): the sets S of constraints of t that the merged J-columns may
    witness, as a dict S -> X with X = L & /\\S.

    A constraint that lies above a column outside J of the meet of t and tp is witnessed there
    and is not a generator.  X ranges over the non-bottom meets of L with sets of generators,
    and S is the set of all constraints of t above X."""
    C = t[2]; n = len(t[0])
    gens = [c for c in C
            if not any((t[0][k] & tp[0][k]) & ~c == 0 for k in range(n) if k not in J)]
    xs = {L}; todo = [L]
    while todo:
        X = todo.pop()
        for c in gens:
            Y = X & c
            if Y not in xs: xs.add(Y); todo.append(Y)
    return {frozenset(c for c in C if X & ~c == 0): X for X in xs if X != 0}

def consensus(t1, t2):
    """Consensus(t1, t2): the family Cons°(t1, t2) of Algorithm 1.

    J ranges over the unions of classes of the meet partition that contain every class whose
    meet type is bottom; results with X <= X' or X' <= X are skipped because they lie below an
    operand; the existential consensus is skipped when some class has meet type bottom.

    Returns the set of non-degenerate results and the number of consensus TTCs built."""
    c1, p1, C1 = t1; c2, p2, C2 = t2
    n = len(c1); top = ttc.W.top
    q = closure(n, ppairs(t1) + ppairs(t2))
    classes = {}
    for i in range(n): classes.setdefault(q[i], []).append(i)
    forced, free = set(), []       # the columns F of Algorithm 1, and the remaining classes
    for K in classes.values():
        v = top
        for i in K: v &= c1[i] & c2[i]
        if v == 0: forced |= set(K)
        else: free.append(K)
    res = set(); built = 0
    for r in range(len(free) + 1):
        for sel in itertools.combinations(free, r):
            J = set(forced)
            for K in sel: J |= set(K)
            if not J: continue
            J = frozenset(J)
            L = R = top
            for j in J: L &= c1[j]; R &= c2[j]
            if L == 0 or R == 0: continue
            D1 = discharge(t1, t2, J, L); D2 = discharge(t2, t1, J, R)
            for S1, X in D1.items():
                for S2, Y in D2.items():
                    if X & ~Y == 0 or Y & ~X == 0: continue
                    rho = consJS(t1, t2, J, S1, S2)
                    built += 1
                    if not degenerate(rho): res.add(rho)
    if not forced:
        e = consE(t1, t2)
        if not degenerate(e): res.add(e)
    return res, built


# ---------- Algorithm 2: saturation ----------

def saturate(T, consensus_fn=consensus, trace=None):
    """Saturate(T): add the consensus family of every pair and reduce, until nothing changes.

    Returns (sat(T), rounds, built), where rounds counts the rounds that changed the typing (the
    loop body runs once more) and built counts the consensus TTCs built.  If trace is a list,
    the typing after each round is appended to it."""
    T = reduce_typing(T); rounds = 0; built = 0
    while True:
        X = set(T)
        for t1 in T:
            for t2 in T:
                r, b = consensus_fn(t1, t2); X |= r; built += b
        T2 = reduce_typing(X)
        if trace is not None: trace.append(T2)
        if T2 == T: return T, rounds, built
        T = T2; rounds += 1

def popcount(x): return bin(x).count("1")
def ceillog2(a): return (a - 1).bit_length()

def weight(t):
    """The weight w(t) of Definition 4: the sum of ceil(log2 |x|) over the class types x and
    over the constraints x that are not column types."""
    comps, part, C = t
    w = sum(ceillog2(popcount(comps[r])) for r in set(part))
    w += sum(ceillog2(popcount(c)) for c in C if c not in comps)
    return w


# ---------- the less pruned variant, for cross-checking ----------

def consensus_all_J(t1, t2):
    """Like consensus, but J ranges over all non-empty sets of columns, no result is skipped,
    and the existential consensus is always formed."""
    c1, p1, C1 = t1; c2, p2, C2 = t2
    n = len(c1)
    res = set(); built = 0
    for J in allJ(n):
        if not J: continue
        L = R = ttc.W.top
        for j in J: L &= c1[j]; R &= c2[j]
        if L == 0 or R == 0: continue
        D1 = discharge(t1, t2, J, L); D2 = discharge(t2, t1, J, R)
        for S1 in D1:
            for S2 in D2:
                rho = consJS(t1, t2, J, S1, S2)
                built += 1
                if not degenerate(rho): res.add(rho)
    e = consE(t1, t2)
    if not degenerate(e): res.add(e)
    return res, built

def saturate_all_J(T, trace=None):
    """Saturation with consensus_all_J.  Returns (sat(T), rounds)."""
    S, rounds, _ = saturate(T, consensus_all_J, trace)
    return S, rounds

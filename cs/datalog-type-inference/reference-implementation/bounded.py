"""TTCs with a bound, as in the second addendum (emptiness constraints).

A bounded TTC (t_1, ..., t_n | p | C | d) is a TTC of ttc.py with a fourth component d, a type
proposition that every individual must satisfy.  It is stored as a tuple (comps, part, C, d),
with comps, part and C as in ttc.py and d a bit mask over the atoms of the current world ttc.W.
The TTCs of ttc.py are the bounded TTCs with d = top.

Everything is kept in normal form (Section 2 of the second addendum): column types and
constraints lie below d, and C holds the minimal elements among the constraints, the column
types and d.

Contents: normalisation, order and meet; the three consensus forms of Definition 2; Reduce,
Discharge and Consensus (Algorithm 1) and Saturate; the weight of Definition 3; exact semantics
by enumeration of abstract models.
"""
import itertools
import ttc
from ttc import World, closure, minset, setparts, subsets, allJ


# ---------- bounded TTCs ----------

def bnorm(comps, pairs, C, d):
    """||(comps | pairs | C | d)||: column types are met over classes and with d; the
    constraints are met with d, and the column types and d itself are added before the min."""
    n = len(comps); part = closure(n, pairs)
    new = []
    for i in range(n):
        x = d
        for j in range(n):
            if part[j] == part[i]: x &= comps[j]
        new.append(x)
    return (tuple(new), part, minset({c & d for c in C} | set(new) | {d}), d)

def bmk(comps, pairs=(), C=(), d=None):
    """The normalised bounded TTC with the given column types, equated pairs of columns,
    constraints and bound (top if omitted)."""
    return bnorm(tuple(comps), list(pairs), set(C), ttc.W.top if d is None else d)

def ppairs(t):
    """The partition of t as a list of pairs (column, representative of its class)."""
    return [(i, t[1][i]) for i in range(len(t[0]))]

def degenerate(t):
    """Bottom is among the constraints: the TTC has no model."""
    return 0 in t[2]

def bleq(t1, t2):
    """t1 <: t2, the order of Section 2."""
    c1, p1, C1, d1 = t1; c2, p2, C2, d2 = t2
    n = len(c1)
    if d1 & ~d2: return False
    if any(c1[i] & ~c2[i] for i in range(n)): return False
    if any(p1[p2[i]] != p1[i] for i in range(n)): return False
    return all(any(c & ~x == 0 for c in C1) for x in C2)

def btleq(T1, T2):
    """T1 <: T2: every member of T1 is below a member of T2."""
    return all(any(bleq(t, u) for u in T2) for t in T1)

def bmeet(t1, t2):
    """The meet of two bounded TTCs; it expresses the conjunction."""
    n = len(t1[0])
    return bnorm(tuple(t1[0][i] & t2[0][i] for i in range(n)), ppairs(t1) + ppairs(t2), t1[2] | t2[2], t1[3] & t2[3])


# ---------- the three consensus forms (Definition 2) ----------

def bconsJS(t1, t2, J, S1, S2):
    """The first form: merge the columns in J, discharging the constraints S1 of t1 and S2 of t2."""
    c1, p1, C1, d1 = t1; c2, p2, C2, d2 = t2; n = len(c1)
    A = B = ttc.W.top
    for j in J: A &= c1[j]; B &= c2[j]
    for c in S1: A &= c
    for c in S2: B &= c
    comps = tuple((A | B) if i in J else (c1[i] & c2[i]) for i in range(n))
    pairs = ppairs(t1) + ppairs(t2) + [(i, j) for i in J for j in J]
    return bnorm(comps, pairs, (C1 - S1) | (C2 - S2), d1 & d2)

def bconsE(t1, t2):
    """The second form, the existential consensus."""
    n = len(t1[0])
    return bnorm(tuple(t1[0][i] & t2[0][i] for i in range(n)), ppairs(t1) + ppairs(t2),
                 {c | x for c in t1[2] for x in t2[2]}, t1[3] & t2[3])

def bconsB(t1, t2, b):
    """The third form, t1 (+)^b t2: t1 covers the models in which b is empty, t2 those in which
    it is inhabited."""
    c1, p1, C1, d1 = t1; c2, p2, C2, d2 = t2; n = len(c1)
    comps = tuple((c1[i] | b) & c2[i] for i in range(n))
    C = {c | b for c in C1} | {c for c in C2 if b & ~c}
    return bnorm(comps, ppairs(t1) + ppairs(t2), C, (d1 | b) & d2)

def atoms_of(x):
    """The atoms below the proposition x, each as a one-bit mask."""
    return [1 << i for i in range(ttc.W.m) if (x >> i) & 1]

def cons_full(t1, t2):
    """Cons(t1, t2): all J, S, S'; the existential consensus; resolution on every atom outside
    the bound of t1 and inside the bound of t2."""
    n = len(t1[0]); res = set()
    for J in allJ(n):
        if not J: continue
        for S1 in subsets(t1[2]):
            for S2 in subsets(t2[2]):
                res.add(bconsJS(t1, t2, J, S1, S2))
    res.add(bconsE(t1, t2))
    for beta in atoms_of(t2[3] & ~t1[3]):
        res.add(bconsB(t1, t2, beta))
    return {r for r in res if not degenerate(r)}


# ---------- Reduce, Consensus (Algorithm 1) and Saturate ----------

def shape(t):
    """Column types, partition and bound."""
    return (t[0], t[1], t[3])

def breduce(X):
    """Reduce: drop the degenerate members, merge the members of each shape, keep the maximal ones."""
    groups = {}
    for t in X:
        if not degenerate(t): groups.setdefault(shape(t), []).append(t)
    merged = []
    for (comps, part, d), g in groups.items():
        C = g[0][2]
        for t in g[1:]: C = minset({c | x for c in C for x in t[2]})
        merged.append((comps, part, minset(C), d))
    return frozenset(t for t in merged if not any(u != t and bleq(t, u) for u in merged))

def bdischarge(t, tp, J, L):
    """Discharge(t, tp, J, L) with L = /\\_{j in J} t_j & d'.  Returns a dict S -> Y."""
    C = t[2]; n = len(t[0]); e0 = t[3] & tp[3]
    gens = [c for c in C
            if not any((t[0][k] & tp[0][k] & e0) & ~c == 0 for k in range(n) if k not in J)]
    ys = {L}; todo = [L]
    while todo:
        Y = todo.pop()
        for c in gens:
            Z = Y & c
            if Z not in ys: ys.add(Z); todo.append(Z)
    return {frozenset(c for c in C if Y & ~c == 0): Y for Y in ys if Y != 0}

def bconsensus(t1, t2):
    """Consensus(t1, t2) for the ordered pair: the pruned family of Algorithm 1.  Returns the
    set of non-degenerate consensus TTCs and the number of TTCs built."""
    c1, p1, C1, d1 = t1; c2, p2, C2, d2 = t2
    n = len(c1); top = ttc.W.top; e0 = d1 & d2
    res = set(); built = 0
    if not any(c & d2 == 0 for c in C1) and not any(c & d1 == 0 for c in C2):
        q = closure(n, ppairs(t1) + ppairs(t2))
        classes = {}
        for i in range(n): classes.setdefault(q[i], []).append(i)
        forced, free = set(), []
        for K in classes.values():
            v = e0
            for i in K: v &= c1[i] & c2[i]
            if v == 0: forced |= set(K)
            else: free.append(K)
        if not forced:
            res.add(bconsE(t1, t2)); built += 1
        for r in range(len(free) + 1):
            for sel in itertools.combinations(free, r):
                J = set(forced)
                for K in sel: J |= set(K)
                if not J: continue
                J = frozenset(J)
                L = d2; R = d1
                for j in J: L &= c1[j]; R &= c2[j]
                if L == 0 or R == 0: continue
                D1 = bdischarge(t1, t2, J, L); D2 = bdischarge(t2, t1, J, R)
                for S1, Y in D1.items():
                    for S2, Z in D2.items():
                        if Y & ~Z == 0 or Z & ~Y == 0: continue
                        res.add(bconsJS(t1, t2, J, S1, S2)); built += 1
    # the third form: t1 in the role "b is empty", for the meets b of proper constraints of t2
    proper = [c for c in C2 if c not in c2]
    bs = set(); todo = []
    for c in proper:
        if c not in bs: bs.add(c); todo.append(c)
    while todo:
        b = todo.pop()
        for c in proper:
            x = b & c
            if x and x not in bs: bs.add(x); todo.append(x)
    for b in bs:
        if b & ~d1:
            res.add(bconsB(t1, t2, b)); built += 1
    return {r for r in res if not degenerate(r)}, built

def bconsensus_full(t1, t2):
    """The unpruned family Cons(t1, t2), in the calling convention of bconsensus."""
    r = cons_full(t1, t2)
    return r, len(r)

def bsaturate(T, consensus_fn=bconsensus, trace=None):
    """Saturate.  Returns the saturated typing, the number of rounds that changed the typing,
    and the number of consensus TTCs built.  With trace, appends the typing after each round."""
    T = breduce(T); rounds = 0; built = 0
    while True:
        X = set(T)
        for t1 in T:
            for t2 in T:
                r, b = consensus_fn(t1, t2); X |= r; built += b
        T2 = breduce(X)
        if trace is not None: trace.append(T2)
        if T2 == T: return T, rounds, built
        T = T2; rounds += 1

def popcount(x): return bin(x).count("1")
def ceillog2(a): return (a - 1).bit_length()

def excluded(T):
    """E(T): the atoms outside the bound of at least one member of T."""
    e = 0
    for t in T: e |= ttc.W.top & ~t[3]
    return e

def bweight(t, E0):
    """The weight of Definition 3, relative to the set E0 of atoms."""
    comps, part, C, d = t
    w = sum(ceillog2(popcount(comps[r])) for r in set(part))
    w += sum(ceillog2(popcount(c)) for c in C if c not in comps)
    w += sum(1 for b in atoms_of(d & E0) if b not in C)
    return w


# ---------- exact semantics ----------

def bsatisfies(t, alpha, e, A):
    """The abstract model (alpha, e, A) satisfies t.  alpha[i] is the index of the atom of
    column i, e[i] the smallest column equal to column i, A the set of inhabited atoms."""
    comps, part, C, d = t
    if A & ~d: return False
    for i in range(len(comps)):
        if not (comps[i] >> alpha[i]) & 1: return False
        if e[part[i]] != e[i]: return False
    return all(c & A for c in C)

def all_models(n):
    """All abstract models of arity n over the current world."""
    W = ttc.W; ms = []
    for alpha in itertools.product(range(W.m), repeat=n):
        base = 0
        for a in alpha: base |= 1 << a
        for e in setparts(n):
            if any(alpha[e[i]] != alpha[i] for i in range(n)): continue
            for A in range(1, 1 << W.m):
                if A & base == base: ms.append((alpha, e, A))
    return ms

def modelset(t, models):
    """The set of models of t among `models`, as a bit mask over their indices."""
    b = 0
    for k, (alpha, e, A) in enumerate(models):
        if bsatisfies(t, alpha, e, A): b |= 1 << k
    return b

def models_of(T, models):
    """The set of models of the typing T among `models`, as a bit mask."""
    b = 0
    for t in T: b |= modelset(t, models)
    return b

def all_bttcs(n):
    """All non-degenerate bounded TTCs of arity n in normal form."""
    W = ttc.W; res = set()
    for d in range(1, W.top + 1):
        sub = [x for x in range(1, W.top + 1) if x & ~d == 0]
        for part in setparts(n):
            reps = sorted(set(part))
            for vals in itertools.product(sub, repeat=len(reps)):
                comps = tuple(vals[reps.index(part[i])] for i in range(n))
                for r in range(0, len(sub) + 1):
                    for C in itertools.combinations(sub, r):
                        t = bnorm(comps, [(i, part[i]) for i in range(n)], set(C), d)
                        if not degenerate(t): res.add(t)
    return sorted(res, key=repr)


# ---------- printing ----------

def bshow(t, nm):
    """The bounded TTC t as (column types | partition | constraints | bound), with columns
    numbered from 1.  nm is a dict from propositions to formulas, as pretty.namer() returns."""
    comps, part, C, d = t; n = len(comps)
    classes = {}
    for i in range(n): classes.setdefault(part[i], []).append(i + 1)
    p = [c for c in classes.values() if len(c) > 1]
    ps = 'id' if not p else '{' + ','.join('{' + ','.join(map(str, c)) + '}' for c in p) + '}'
    f = lambda x: nm.get(x, bin(x))
    return f"({', '.join(f(c) for c in comps)} | {ps} | {{{', '.join(sorted(f(c) for c in C))}}} | {f(d)})"

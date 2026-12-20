"""Pretty-printer for TTCs: finds a short formula for each proposition of the current world."""
import ttc, itertools

def namer():
    """A dict from propositions (bit masks) of the current world to short formulas.  T is top,
    F is bottom, ~ is negation.  Propositions without a short formula are missing."""
    W = ttc.W
    lits = {}
    for s in W.syms:
        lits[s] = W.sym[s]; lits['~' + s] = W.neg(W.sym[s])
    best = {W.top: 'T', 0: 'F'}
    for nme, v in lits.items(): best.setdefault(v, nme)
    # conjunctions of up to 3 literals, then disjunctions of up to 3 of those
    conj = dict(best)
    names = list(lits.items())
    for r in (2, 3):
        for combo in itertools.combinations(names, r):
            v = W.top
            for _, x in combo: v &= x
            conj.setdefault(v, '&'.join(n for n, _ in combo))
    terms = [(n, v) for v, n in conj.items() if v not in (0,)]
    out = dict(conj)
    for r in (2, 3):
        for combo in itertools.combinations(terms, r):
            v = 0
            for _, x in combo: v |= x
            nm = ' | '.join(('(' + n + ')') if '&' in n else n for n, _ in combo)
            if v not in out or len(nm) < len(out[v]): out[v] = nm
    return out

def show(t, nm):
    """The TTC t as (column types | partition | constraints), with columns numbered from 1."""
    comps, part, C = t
    n = len(comps)
    classes = {}
    for i in range(n): classes.setdefault(part[i], []).append(i + 1)
    p = [c for c in classes.values() if len(c) > 1]
    ps = 'id' if not p else '{' + ','.join('{' + ','.join(map(str, c)) + '}' for c in p) + '}'
    return f"({', '.join(nm.get(c, bin(c)) for c in comps)} | {ps} | {{{', '.join(sorted(nm.get(c, bin(c)) for c in C))}}})"

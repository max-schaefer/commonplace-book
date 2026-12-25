"""Proposition 3 of the third addendum: programs that use the extensionals one column at a time
are typed exactly.

Random programs in which the arguments of every extensional atom are all existentially
quantified at the atom, except at most one, and in which every equality under a negation has a
variable of its own: it is a conjunct y = z of a conjunction directly under the quantifier for
y, and y occurs in no other equality of that conjunction.  The generator writes such equalities
under negations, with either side first.  Atoms of relation variables may repeat an argument,
also under a negation; the normal form writes that as 'exists y. (... & x = y)', which has the
same form.  Otherwise the programs are as in addendum3_soundness.py, with negation and with
definitions that may be recursive.  For every program phi, every set V of its free variables
and every database of a pool of random databases that satisfy the exact-fit schema:

    the upper type U_V(phi), the lower type L_V(phi) and the closure
    'exists (the free variables outside V). phi' hold under the same assignments.

The third run repeats the first without the witness rule (W), which Proposition 3 does not need.

Expected: 1,600 programs in two runs, of which 807 contain a negation, 823 a definition and 239
an equality under a negation; 4,284 pairs of a program and a set V; no difference, and none
without the witness rule.
"""
import random, itertools, time
import ttc
from ttc import World
import two_sided
from two_sided import lower, upper, holds, fv, distinct, random_database, satisfies_schema
from addendum3_soundness import contains

def with_equality(rnd, y, z, body):
    """body & y = z, for a variable y that is bound directly above and occurs in no equality that
    is a conjunct of body; the conjuncts and the sides of the equality come in a random order."""
    eq = ('eq', y, z) if rnd.random() < 0.5 else ('eq', z, y)
    return ('and', body, eq) if rnd.random() < 0.5 else ('and', eq, body)

def program(rnd, depth, scope, rels, names, S, props, eq_ok=True):
    """A random column-wise program.  eq_ok: not under a negation, so equalities may be written
    anywhere."""
    r = rnd.random()
    if depth == 0 or r < 0.25:
        r = rnd.random()
        if rels and r < 0.3:
            q = rnd.choice(sorted(rels))
            return ('rel', q, tuple(rnd.choice(scope) for _ in range(rels[q])))
        if r < 0.65:                                       # a projection atom
            e = rnd.choice(sorted(S)); n = len(S[e])
            keep = rnd.choice(list(range(n)) + [None])
            args = [rnd.choice(scope) if i == keep else f"y{next(names)}" for i in range(n)]
            f = ('ext', e, tuple(args))
            for i in range(n):
                if i != keep: f = ('ex', args[i], f)
            return f
        if r < 0.9: return ('lit', rnd.choice(scope), rnd.choice(props))
        if eq_ok: return ('eq', rnd.choice(scope), rnd.choice(scope))
        y = f"y{next(names)}"
        return ('ex', y, with_equality(rnd, y, rnd.choice(scope), ('lit', y, rnd.choice(props))))
    sub = lambda sc, rl, eq: program(rnd, depth - 1, sc, rl, names, S, props, eq)
    if r < 0.45: return ('and', sub(scope, rels, eq_ok), sub(scope, rels, eq_ok))
    if r < 0.58: return ('or', sub(scope, rels, eq_ok), sub(scope, rels, eq_ok))
    if r < 0.74:
        y = f"y{next(names)}"; body = sub(scope + [y], rels, eq_ok)
        if not eq_ok and rnd.random() < 0.5: body = with_equality(rnd, y, rnd.choice(scope), body)
        return ('ex', y, body)
    if r < 0.86: return ('not', sub(scope, {}, False))
    q = f"r{next(names)}"; arity = rnd.choice([1, 2])
    params = tuple(f"p{next(names)}" for _ in range(arity))
    body = sub(list(params), {**rels, q: arity}, eq_ok)
    return ('def', q, params, body, sub(scope, {**rels, q: arity}, eq_ok))

def equality_under_negation(f, negated=False):
    if f[0] == 'eq': return negated
    if f[0] == 'not': negated = True
    return any(isinstance(g, tuple) and g and isinstance(g[0], str) and equality_under_negation(g, negated)
               for g in f[1:])

def run(nprog, ndb, seed, depth=4, witness=True):
    two_sided.WITNESS = witness
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    S = {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    rnd = random.Random(seed); dbs = []
    while len(dbs) < ndb:
        db = random_database(rnd, S, max_atoms=3, max_copies=2)
        if db is not None:
            assert satisfies_schema(db, S); dbs.append(db)
    names = itertools.count()
    progs = with_not = with_def = with_eq = pairs = diff_upper = diff_lower = 0
    while progs < nprog:
        phi = distinct(program(rnd, depth, ['x', 'y'], {}, names, S, props))
        if not contains(phi, 'ext'): continue
        progs += 1; with_not += contains(phi, 'not'); with_def += contains(phi, 'def')
        with_eq += equality_under_negation(phi)
        free = sorted(fv(phi))
        types = [(V, lower(phi, V, S), upper(phi, S, V)) for k in range(len(free) + 1)
                 for V in itertools.combinations(free, k)]
        pairs += len(types)
        for db in dbs:
            D = range(len(db[0]))
            table = {t: holds(phi, db, dict(zip(free, t))) for t in itertools.product(D, repeat=len(free))}
            for V, lo, up in types:
                pos = [free.index(v) for v in V]
                closure = {tuple(t[i] for i in pos) for t, truth in table.items() if truth}
                for t in itertools.product(D, repeat=len(V)):
                    s = dict(zip(V, t))
                    diff_upper += holds(up, db, s) != (t in closure)
                    diff_lower += holds(lo, db, s) != (t in closure)
    two_sided.WITNESS = True
    print(f"  {'' if witness else 'without the witness rule: '}"
          f"{progs} programs ({with_not} with a negation, {with_def} with a definition, {with_eq} with an "
          f"equality under a negation), {ndb} databases; {pairs} pairs of a program and a set V; assignments "
          f"on which U_V(phi) and the closure differ: {diff_upper}, on which L_V(phi) and the closure "
          f"differ: {diff_lower}", flush=True)

if __name__ == "__main__":
    t0 = time.time()
    run(800, 30, 1)
    run(800, 30, 2)
    run(800, 30, 1, witness=False)
    print(f"({time.time() - t0:.0f}s)")

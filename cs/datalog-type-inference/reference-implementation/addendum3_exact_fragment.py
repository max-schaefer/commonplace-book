"""Proposition 3 of the third addendum: programs that use the extensionals one column at a time
are typed exactly.

Random programs in which the arguments of every extensional atom are all existentially
quantified at the atom, except at most one, and in which no equality is written under a
negation.  Atoms of relation variables may repeat an argument, also under a negation; the
normal form writes that as 'exists y. (... & x = y)', which the one-point rule removes again.
Otherwise the programs are as in addendum3_soundness.py, with negation and with definitions
that may be recursive.  For every program phi, every set V of its free variables and every
database of a pool of random databases that satisfy the exact-fit schema:

    phi and its upper type U(phi) hold under the same assignments, and
    the lower type L_V(phi) and 'exists (the free variables outside V). phi' do.

The third run repeats the first without the witness rule (W), which Proposition 3 does not need.

Expected: 1,600 programs in two runs, of which 821 contain a negation and 782 a definition;
4,167 pairs of a program and a set V; no difference, and none without the witness rule.
"""
import random, itertools, time
import ttc
from ttc import World
import two_sided
from two_sided import lower, upper, holds, projection_holds, fv, distinct, random_database, satisfies_schema
from addendum3_soundness import contains

def program(rnd, depth, scope, rels, names, S, props, eq_ok=True):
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
        if r < 0.9 or not eq_ok: return ('lit', rnd.choice(scope), rnd.choice(props))
        return ('eq', rnd.choice(scope), rnd.choice(scope))
    sub = lambda sc, rl, eq: program(rnd, depth - 1, sc, rl, names, S, props, eq)
    if r < 0.45: return ('and', sub(scope, rels, eq_ok), sub(scope, rels, eq_ok))
    if r < 0.58: return ('or', sub(scope, rels, eq_ok), sub(scope, rels, eq_ok))
    if r < 0.74:
        y = f"y{next(names)}"
        return ('ex', y, sub(scope + [y], rels, eq_ok))
    if r < 0.86: return ('not', sub(scope, {}, False))
    q = f"r{next(names)}"; arity = rnd.choice([1, 2])
    params = tuple(f"p{next(names)}" for _ in range(arity))
    body = sub(list(params), {**rels, q: arity}, eq_ok)
    return ('def', q, params, body, sub(scope, {**rels, q: arity}, eq_ok))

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
    progs = with_not = with_def = pairs = diff_upper = diff_lower = 0
    while progs < nprog:
        phi = distinct(program(rnd, depth, ['x', 'y'], {}, names, S, props))
        if not contains(phi, 'ext'): continue
        progs += 1; with_not += contains(phi, 'not'); with_def += contains(phi, 'def')
        free = sorted(fv(phi)); up = upper(phi, S)
        lows = [(V, lower(phi, V, S)) for k in range(len(free) + 1) for V in itertools.combinations(free, k)]
        pairs += len(lows)
        for db in dbs:
            D = range(len(db[0]))
            for t in itertools.product(D, repeat=len(free)):
                s = dict(zip(free, t))
                diff_upper += holds(phi, db, s) != holds(up, db, s)
            for V, lo in lows:
                for t in itertools.product(D, repeat=len(V)):
                    s = dict(zip(V, t))
                    diff_lower += holds(lo, db, s) != projection_holds(phi, V, db, s)
    two_sided.WITNESS = True
    print(f"  {'' if witness else 'without the witness rule: '}"
          f"{progs} programs ({with_not} with a negation, {with_def} with a definition), {ndb} databases; "
          f"{pairs} pairs of a program and a set V; assignments on which phi and U(phi) differ: {diff_upper}, "
          f"on which L_V(phi) and the projection differ: {diff_lower}", flush=True)

if __name__ == "__main__":
    t0 = time.time()
    run(800, 30, 1)
    run(800, 30, 2)
    run(800, 30, 1, witness=False)
    print(f"({time.time() - t0:.0f}s)")

"""Theorem 1 of the third addendum: the lower and upper types are sound.

(1) Random programs over the extensionals e, f (binary) and g (ternary), with type literals,
equalities, conjunction, disjunction, existential quantifiers, negation of subformulas without
free relation variables, and definitions of unary and binary relations, which may be recursive.
The generator repeats arguments in atoms, and `distinct` brings every program into the normal
form with pairwise distinct arguments; the two forms are compared as well.  For every program
phi, every set V of its free variables and every database of a pool of random databases that
satisfy the exact-fit schema:

    phi implies its upper type U(phi) under every assignment, and
    the lower type L_V(phi) implies 'exists (the free variables outside V). phi'.

The third run uses programs that define a binary relation and then use its projections.

(2) The calculus replaces a lower or upper relation whose body contains no relation variable by
that body.  Every such replacement that occurs while the programs of a further run are typed is
compared with the definition it replaces, on all assignments in a pool of databases.  A body
can land under a quantifier that binds one of its own variable names, and a bound variable must
then be renamed.  Random programs seldom need that, so the first case is a hand-made instance.

Expected: (1) 3,200 programs in three runs, of which 1,488 contain a negation and 2,063 a
definition, and 2,620 are generated with a repeated argument; the normal form never differs
from the program as generated; 10,769 pairs of a program and a set V, of which 5,493 have a
lower type other than 'false'; no violation.  (2) the hand-made case keeps its truth value;
7,499 replacements in 1,500 programs, none of which differs from its definition.
"""
import random, itertools, time
import ttc
from ttc import World
import two_sided
from two_sided import holds, projection_holds, fv, distinct, random_database, satisfies_schema, BOT

def program(rnd, depth, scope, rels, names, S, props):
    """A random program.  scope: the element variables that may occur free; rels: the relation
    variables that may occur free, with their arities; names: a counter for fresh names."""
    r = rnd.random()
    if depth == 0 or r < 0.22:
        r = rnd.random()
        if rels and r < 0.3:
            q = rnd.choice(sorted(rels))
            return ('rel', q, tuple(rnd.choice(scope) for _ in range(rels[q])))
        if r < 0.65:
            e = rnd.choice(sorted(S))
            return ('ext', e, tuple(rnd.choice(scope) for _ in S[e]))
        if r < 0.92: return ('lit', rnd.choice(scope), rnd.choice(props))
        return ('eq', rnd.choice(scope), rnd.choice(scope))
    if r < 0.45: return ('and', program(rnd, depth - 1, scope, rels, names, S, props),
                         program(rnd, depth - 1, scope, rels, names, S, props))
    if r < 0.57: return ('or', program(rnd, depth - 1, scope, rels, names, S, props),
                         program(rnd, depth - 1, scope, rels, names, S, props))
    if r < 0.76:
        y = f"y{next(names)}"
        return ('ex', y, program(rnd, depth - 1, scope + [y], rels, names, S, props))
    if r < 0.86: return ('not', program(rnd, depth - 1, scope, {}, names, S, props))
    q = f"r{next(names)}"; arity = rnd.choice([1, 2])
    params = tuple(f"p{next(names)}" for _ in range(arity))
    body = program(rnd, depth - 1, list(params), {**rels, q: arity}, names, S, props)
    return ('def', q, params, body, program(rnd, depth - 1, scope, {**rels, q: arity}, names, S, props))

def contains(f, kind):
    return f[0] == kind or any(isinstance(g, tuple) and g and isinstance(g[0], str) and contains(g, kind)
                               for g in f[1:])

def with_definition(rnd, depth, names, S, props):
    """A program that defines a binary relation and then uses projections of it."""
    q = f"r{next(names)}"; params = (f"p{next(names)}", f"p{next(names)}")
    body = program(rnd, depth - 1, list(params), {q: 2}, names, S, props)
    u = f"y{next(names)}"
    use = rnd.choice([('rel', q, ('x', u)), ('rel', q, (u, 'x')), ('rel', q, ('x', 'y'))])
    rest = ('ex', u, rnd.choice([use, ('and', use, program(rnd, depth - 2, ['x', 'y', u], {q: 2}, names, S, props))]))
    return ('def', q, params, body, rest)

def setting(rnd, ndb):
    """The world, the schema, the type propositions for literals and a pool of ndb databases."""
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    S = {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    dbs = []
    while len(dbs) < ndb:
        db = random_database(rnd, S, max_atoms=3, max_copies=2)
        if db is not None:
            assert satisfies_schema(db, S); dbs.append(db)
    return S, props, dbs

def run(nprog, ndb, seed, depth=4, definitions=False, calc=two_sided):
    """Part (1) for nprog programs and ndb databases, with the calculus of the module calc."""
    rnd = random.Random(seed); S, props, dbs = setting(rnd, ndb)
    names = itertools.count()
    n = dict(programs=0, negation=0, definition=0, repeated=0, pairs=0, nontrivial=0,
             bad_normal=0, bad_upper=0, bad_lower=0)
    while n['programs'] < nprog:
        written = (with_definition(rnd, depth, names, S, props) if definitions
                   else program(rnd, depth, ['x', 'y'], {}, names, S, props))
        if not contains(written, 'ext'): continue
        phi = distinct(written)
        n['programs'] += 1; n['negation'] += contains(phi, 'not'); n['definition'] += contains(phi, 'def')
        n['repeated'] += phi != written
        free = sorted(fv(phi)); up = calc.upper(phi, S)
        lows = []
        for k in range(len(free) + 1):
            for V in itertools.combinations(free, k):
                lo = calc.lower(phi, V, S); lows.append((V, lo)); n['pairs'] += 1; n['nontrivial'] += lo != BOT
        for db in dbs:
            D = range(len(db[0]))
            for t in itertools.product(D, repeat=len(free)):
                s = dict(zip(free, t)); truth = holds(phi, db, s)
                if truth != holds(written, db, s): n['bad_normal'] += 1
                if truth and not holds(up, db, s): n['bad_upper'] += 1
            for V, lo in lows:
                if lo == BOT: continue
                for t in itertools.product(D, repeat=len(V)):
                    s = dict(zip(V, t))
                    if holds(lo, db, s) and not projection_holds(phi, V, db, s): n['bad_lower'] += 1
    return n

def report(n, ndb):
    print(f"  {n['programs']} programs ({n['negation']} with a negation, {n['definition']} with a definition, "
          f"{n['repeated']} with a repeated argument as generated), {ndb} databases; {n['pairs']} pairs of a "
          f"program and a set V, lower type not 'false' for {n['nontrivial']}; assignments on which the normal "
          f"form differs from the program as generated: {n['bad_normal']}; violations of 'phi implies U(phi)': "
          f"{n['bad_upper']}, of 'L_V(phi) implies the projection': {n['bad_lower']}", flush=True)

def captured_case(calc=two_sided):
    """[r(p) == all z. (~b(z) | a(z) | c(p))] exists z. (b(z) & r(z)), where the body is put under
    a quantifier for z.  Returns the truth values of the definition and of what replaces it, in
    a database with one element in b only and one in b and c."""
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    body = ('all', 'z', ('or', ('lit', 'z', W.neg(b)), ('or', ('lit', 'z', a), ('lit', 'p', c))))
    rest = ('ex', 'z', ('and', ('lit', 'z', b), ('rel', 'r', ('z',))))
    atom = lambda true: next(i for i in range(W.m) if all(((W.sym[k] >> i) & 1) == (k in true) for k in 'abc'))
    db = ([atom('b'), atom('bc')], {}, {})
    return holds(('def', 'r', ('p',), body, rest), db, {}), holds(calc.define((('r', ('p',), body),), rest), db, {})

def inlining(nprog, ndb, seed, depth=4, calc=two_sided):
    """Part (2): the replacements made by calc.define while nprog programs are typed."""
    rnd = random.Random(seed); S, props, dbs = setting(rnd, ndb)
    plain, replaced = captured_case(calc)
    fixed = int(plain != replaced)
    recorded = set(); original = calc.define
    def recording(table, rest):
        res = original(table, rest); table = tuple(table)
        if table and not calc.relations(('defs', table, rest)):
            kept = len(res[1]) if res[0] == 'defs' else 1 if res[0] == 'def' else 0
            if kept < len(table): recorded.add((('defs', table, rest), res))
        return res
    calc.define = recording
    try:
        names = itertools.count(); progs = 0
        while progs < nprog:
            phi = distinct(with_definition(rnd, depth, names, S, props))
            if not contains(phi, 'ext'): continue
            progs += 1; free = sorted(fv(phi)); calc.upper(phi, S)
            for k in range(len(free) + 1):
                for V in itertools.combinations(free, k): calc.lower(phi, V, S)
    finally:
        calc.define = original
    compared = different = 0
    for plain, res in sorted(recorded, key=repr):
        free = sorted(fv(plain) | fv(res))
        if len(free) > 3: continue
        compared += 1; differs = False
        for db in dbs:
            for t in itertools.product(range(len(db[0])), repeat=len(free)):
                s = dict(zip(free, t))
                if holds(plain, db, s) != holds(res, db, s): differs = True
        different += differs
    return dict(programs=nprog, compared=compared, different=different, fixed=fixed)

if __name__ == "__main__":
    t0 = time.time()
    print("(1) soundness of the upper and the lower types")
    for nprog, seed, definitions in ((1200, 1, False), (1200, 2, False), (800, 3, True)):
        report(run(nprog, 30, seed, definitions=definitions), 30)
    print("(2) relations without recursion replaced by their bodies")
    n = inlining(1500, 12, 3)
    print(f"  the body under a quantifier for one of its own variable names: "
          f"{'same truth value' if not n['fixed'] else 'DIFFERENT truth value'}")
    print(f"  {n['programs']} programs, {n['compared']} different replacements compared with the definitions "
          f"they replace on 12 databases: {n['different']} differ")
    print(f"({time.time() - t0:.0f}s)")

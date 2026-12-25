"""Theorem 1 of the third addendum: the upper and the lower types are sound.

(1) Random programs over the extensionals e, f (binary) and g (ternary), with type literals,
equalities, conjunction, disjunction, existential quantifiers, negation of subformulas without
free relation variables, and definitions of unary and binary relations, which may be recursive.
The generator repeats arguments in atoms, and `distinct` brings every program into the normal
form with pairwise distinct arguments; the two forms are compared as well.  For every program
phi, every set V of its free variables and every database of a pool of random databases that
satisfy the exact-fit schema, with the closure 'exists (the free variables outside V). phi':

    the closure implies the upper type U_V(phi), and
    the lower type L_V(phi) implies the closure.

The theorem is about instances.  So for every program with the free variables x and y the same
is checked for the index that renames x to y, and for the one that renames y to x, against the
program with that renaming carried out.

The third run uses programs that define a binary relation and then use its projections.  In
the fourth run more than a third of the leaves of a program are equalities.

(2) The calculus replaces a lower or upper relation whose body contains no relation variable by
that body.  Every such replacement that occurs while the programs of a further run are typed is
compared with the definition it replaces, on all assignments in a pool of databases.  A body
can land under a quantifier that binds one of its own variable names, and a bound variable must
then be renamed.  Random programs seldom need that, so the first case is a hand-made instance.

Expected: (1) 4,000 programs in four runs, of which 1,881 contain a negation and 2,500 a
definition, and 3,223 are generated with a repeated argument; the normal form never differs
from the program as generated; 13,566 pairs of a program and a set V, of which 6,983 have a
lower type other than 'false', and 11,248 indices with a renaming; no violation.  (2) the
hand-made case keeps its truth value; 9,634 replacements in 1,500 programs, none of which
differs from its definition.
"""
import random, itertools, time
import ttc
from ttc import World
import two_sided
from two_sided import holds, fv, distinct, rename, random_database, satisfies_schema, BOT

MIX = (0.3, 0.65, 0.92)          # the leaves: relation atoms, extensional atoms, literals; the rest equalities
EQUALITIES = (0.2, 0.45, 0.65)   # the same with more than a third of the leaves equalities

def program(rnd, depth, scope, rels, names, S, props, mix=MIX):
    """A random program.  scope: the element variables that may occur free; rels: the relation
    variables that may occur free, with their arities; names: a counter for fresh names; mix:
    the thresholds for the kinds of leaves."""
    r = rnd.random()
    if depth == 0 or r < 0.22:
        r = rnd.random()
        if rels and r < mix[0]:
            q = rnd.choice(sorted(rels))
            return ('rel', q, tuple(rnd.choice(scope) for _ in range(rels[q])))
        if r < mix[1]:
            e = rnd.choice(sorted(S))
            return ('ext', e, tuple(rnd.choice(scope) for _ in S[e]))
        if r < mix[2]: return ('lit', rnd.choice(scope), rnd.choice(props))
        return ('eq', rnd.choice(scope), rnd.choice(scope))
    sub = lambda scope, rels: program(rnd, depth - 1, scope, rels, names, S, props, mix)
    if r < 0.45: return ('and', sub(scope, rels), sub(scope, rels))
    if r < 0.57: return ('or', sub(scope, rels), sub(scope, rels))
    if r < 0.76:
        y = f"y{next(names)}"
        return ('ex', y, sub(scope + [y], rels))
    if r < 0.86: return ('not', sub(scope, {}))
    q = f"r{next(names)}"; arity = rnd.choice([1, 2])
    params = tuple(f"p{next(names)}" for _ in range(arity))
    body = sub(list(params), {**rels, q: arity})
    return ('def', q, params, body, sub(scope, {**rels, q: arity}))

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

def mismatches(phi, free, types, dbs, written=None):
    """Compares the program phi, with the free variables `free`, with its types on the databases
    dbs.  types is a list of triples (V, lower type, upper type).  Returns the numbers of
    assignments on which the closure of phi over the variables outside V holds and the upper
    type fails, on which the lower type holds and the closure fails, and on which phi differs
    from the program `written`."""
    bad_upper = bad_lower = bad_normal = 0
    for db in dbs:
        D = range(len(db[0])); table = {}
        for t in itertools.product(D, repeat=len(free)):
            s = dict(zip(free, t)); table[t] = holds(phi, db, s)
            if written is not None and table[t] != holds(written, db, s): bad_normal += 1
        for V, lo, up in types:
            pos = [free.index(v) for v in V]
            closure = {tuple(t[i] for i in pos) for t, truth in table.items() if truth}
            for t in itertools.product(D, repeat=len(V)):
                s = dict(zip(V, t))
                if t in closure and not holds(up, db, s): bad_upper += 1
                if t not in closure and lo != BOT and holds(lo, db, s): bad_lower += 1
    return bad_upper, bad_lower, bad_normal

def run(nprog, ndb, seed, depth=4, definitions=False, calc=two_sided, mix=MIX):
    """Part (1) for nprog programs and ndb databases, with the calculus of the module calc."""
    rnd = random.Random(seed); S, props, dbs = setting(rnd, ndb)
    names = itertools.count()
    n = dict(programs=0, negation=0, definition=0, repeated=0, pairs=0, nontrivial=0, renamed=0,
             bad_normal=0, bad_upper=0, bad_lower=0)
    def count(bad):
        n['bad_upper'] += bad[0]; n['bad_lower'] += bad[1]; n['bad_normal'] += bad[2]
    while n['programs'] < nprog:
        written = (with_definition(rnd, depth, names, S, props) if definitions
                   else program(rnd, depth, ['x', 'y'], {}, names, S, props, mix))
        if not contains(written, 'ext'): continue
        phi = distinct(written)
        n['programs'] += 1; n['negation'] += contains(phi, 'not'); n['definition'] += contains(phi, 'def')
        n['repeated'] += phi != written
        free = sorted(fv(phi)); types = []
        for k in range(len(free) + 1):
            for V in itertools.combinations(free, k):
                lo = calc.lower(phi, V, S); types.append((V, lo, calc.upper(phi, S, V)))
                n['pairs'] += 1; n['nontrivial'] += lo != BOT
        count(mismatches(phi, free, types, dbs, written))
        for src, dst in ((('x', 'y'), ('y', 'x')) if free == ['x', 'y'] else ()):
            ren = {src: dst}; types = []
            for V in ((), (dst,)):
                types.append((V, calc.bound('L', phi, V, S, ren, {}), calc.bound('U', phi, V, S, ren, {})))
                n['renamed'] += 1
            count(mismatches(rename(phi, ren), [dst], types, dbs))
    return n

def report(n, ndb):
    print(f"  {n['programs']} programs ({n['negation']} with a negation, {n['definition']} with a definition, "
          f"{n['repeated']} with a repeated argument as generated), {ndb} databases; {n['pairs']} pairs of a "
          f"program and a set V, lower type not 'false' for {n['nontrivial']}; {n['renamed']} indices with a "
          f"renaming; assignments on which the normal form differs from the program as generated: "
          f"{n['bad_normal']}; violations of 'the closure implies the upper type': {n['bad_upper']}, of "
          f"'the lower type implies the closure': {n['bad_lower']}", flush=True)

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
            progs += 1; free = sorted(fv(phi))
            for k in range(len(free) + 1):
                for V in itertools.combinations(free, k): calc.lower(phi, V, S); calc.upper(phi, S, V)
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
    for nprog, seed, definitions, mix in ((1200, 1, False, MIX), (1200, 2, False, MIX), (800, 3, True, MIX),
                                          (800, 4, False, EQUALITIES)):
        report(run(nprog, 30, seed, definitions=definitions, mix=mix), 30)
    print("(2) relations without recursion replaced by their bodies")
    n = inlining(1500, 12, 3)
    print(f"  the body under a quantifier for one of its own variable names: "
          f"{'same truth value' if not n['fixed'] else 'DIFFERENT truth value'}")
    print(f"  {n['programs']} programs, {n['compared']} different replacements compared with the definitions "
          f"they replace on 12 databases: {n['different']} differ")
    print(f"({time.time() - t0:.0f}s)")

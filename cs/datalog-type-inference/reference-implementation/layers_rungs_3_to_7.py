"""Checks for the layered account "Upper and lower types for Datalog, in layers", rungs 3 to 7:
disjunction, equality, recursion, negation and hypotheses.  The tree queries, their closed
forms and the path database are those of layers_rungs_0_to_2.py.

From rung 4 on an abstract model also records which visible variables have the same value.
For such a model the canonical database has a spare element for every inhabited atom and one
element for every class of equal variables, and every extensional is the product of its
column types.  It is the largest database with that abstract model.

The script checks, for the first schema of layers_rungs_0_to_2.py unless it says otherwise:

 1. the upper type is best on rungs 3, 4 and 5 (Propositions 7, 10 and 12): for random programs
    without negation, with disjunction, then also with equalities, then also with definitions,
    and for every set V of their free variables, the upper type holds in an abstract model
    exactly if the projection of the program to V holds in the canonical database;
 2. rung 4 (Corollary 3): for two forward tree queries with different roots, without and with
    the equality of the roots as a further conjunct, both types against the closed forms in
    the abstract models with equalities, and for every abstract model outside the lower type
    in which the equality holds, the path database with the other root at the same element or
    at a spare one;
 3. rung 3 (Proposition 8): for forward tree queries with a common root, no two of which enter
    the same extensional through the same column at the root, the lower type of their
    disjunction is the disjunction of the closed forms, and for every abstract model outside
    it the union of the path databases is a database in which every disjunct fails at the
    root; for disjuncts that do share such an entry, the cases in which the construction does
    not apply are counted;
 4. rung 6 (Corollary 4): for the negation of a forward tree query, in nested and in flat
    form, the upper type is the negated closed form l(tree) and the lower type is the negated
    closed form u(tree);
 5. rung 7 (Proposition 15): for a tree query and a set of inhabited atoms in which every node
    other than the root has the type that the query asks of it, both closed forms and the
    query agree with the type of the root, in the abstract models and in random databases;
 6. the examples of Sections 5 to 8 of the document, on all admissible sets of atoms: the
    disjunction that the database decides (Example 6) and its merged form, the solved
    equality, the atom with a repeated argument and the join of Example 7, the recursion
    through a witness of Example 8 with a database for every abstract model outside its best
    lower type, and the negated programs of Examples 9 and 10;
 7. Proposition 9, with a schema in which a second extensional g has the column types of e:
    the two programs have the same best lower type, and there are abstract models in which
    the first disjunction must hold and a database refutes the second;
 8. Definition 6: the universal quantifier of a witness term over an inner type that contains
    relation atoms and equalities without its variables is equivalent to a conjunction over
    atoms, which is a type; on random inner types and databases.

Every statement is an assertion; the counts are printed.
"""
import itertools, random
import ttc
from ttc import World
from pretty import namer
from two_sided import (lower, upper, holds, projection_holds, random_database, satisfies_schema, distinct, fv,
                       conj, disj, conj_all, exists, forall, show, BOT, TOP)
import layers_rungs_0_to_2 as R

# ---------- random programs without negation ----------

def program(rnd, depth, scope, rels, names, props, features):
    """A random program without negation.  features is a subset of {'or', 'eq', 'def'}: without
    'eq' there are no equalities and the arguments of an atom are distinct, and without 'def'
    there are no relation variables."""
    r = rnd.random()
    if depth == 0 or r < 0.25:
        r = rnd.random()
        if rels and r < 0.3:
            q = rnd.choice(sorted(rels))
            return ('rel', q, tuple(rnd.choice(scope) for _ in range(rels[q])))
        if r < 0.65:
            e = rnd.choice(sorted(R.SCHEMA)); n = len(R.SCHEMA[e])
            if 'eq' in features: return ('ext', e, tuple(rnd.choice(scope) for _ in range(n)))
            if len(scope) >= n: return ('ext', e, tuple(rnd.sample(scope, n)))
        if 'eq' in features and r > 0.9: return ('eq', rnd.choice(scope), rnd.choice(scope))
        return ('lit', rnd.choice(scope), rnd.choice(props))
    sub = lambda scope, rels: program(rnd, depth - 1, scope, rels, names, props, features)
    if r < 0.5: return ('and', sub(scope, rels), sub(scope, rels))
    if r < 0.62 and 'or' in features: return ('or', sub(scope, rels), sub(scope, rels))
    if r < 0.86 or 'def' not in features:
        y = f"y{next(names)}"
        return ('ex', y, sub(scope + [y], rels))
    q = f"r{next(names)}"; params = tuple(f"p{next(names)}" for _ in range(rnd.choice([1, 2])))
    return ('def', q, params, sub(list(params), {**rels, q: len(params)}), sub(scope, {**rels, q: len(params)}))

def contains(f, kind):
    return f[0] == kind or any(isinstance(g, tuple) and g and isinstance(g[0], str) and contains(g, kind) for g in f[1:])

# ---------- abstract models with equalities ----------

def partitions(V, alpha):
    """The partitions of the variables V into classes of variables with the same atom."""
    if not V: return [[]]
    res = []
    for rest in partitions(V[1:], alpha):
        res.append([(V[0],)] + rest)
        for i, cls in enumerate(rest):
            if alpha[cls[0]] == alpha[V[0]]: res.append(rest[:i] + [(V[0],) + cls] + rest[i + 1:])
    return res

def canonical(A, alpha, classes):
    """The largest database with the inhabited atoms A in which the variables of a class have
    one value and different classes have different values, with that assignment."""
    atoms = sorted(A); s = {}
    for cls in classes:
        atoms.append(alpha[cls[0]])
        for v in cls: s[v] = len(atoms) - 1
    return (atoms, {e: set(itertools.product(*R.columns(atoms, e))) for e in R.SCHEMA}, {}), s

# ---------- the checks ----------

def check_upper(rnd, props, n, features, per_program):
    counts = dict(programs=0, pairs=0, models=0, hold=0, disjunction=0, equality=0, definition=0)
    while counts['programs'] < n:
        f = distinct(program(rnd, 3, ['x', 'y'], {}, itertools.count(1), props, features))
        free = sorted(fv(f))
        counts['programs'] += 1
        for kind in ('or', 'eq', 'def'): counts[{'or': 'disjunction', 'eq': 'equality', 'def': 'definition'}[kind]] += contains(f, kind)
        for k in range(len(free) + 1):
            for V in itertools.combinations(free, k):
                U = upper(f, R.SCHEMA, set(V)); counts['pairs'] += 1
                for A in R.sample_sets(rnd, per_program, most=3):
                    for image in itertools.product(A, repeat=k):
                        alpha = dict(zip(V, image))
                        for classes in partitions(list(V), alpha):
                            db, s = canonical(A, alpha, classes); counts['models'] += 1
                            truth = projection_holds(f, list(V), db, s)
                            assert holds(U, db, s) == truth
                            counts['hold'] += truth
    return counts

def check_equal_roots(rnd, props, n, per_query):
    """Two forward tree queries with different roots, without and with the equality of the
    roots as a further conjunct: both types against the closed forms in the abstract models
    with equalities, and a database for every abstract model outside the lower type."""
    counts = dict(queries=0, models=0, outside=0)
    V = ['x1', 'x2']
    while counts['queries'] < n:
        trees = {v: R.random_root(rnd, props, forward=True, depth=2, least=1) for v in V}
        if sum(R.size(t) for t in trees.values()) > 4: continue
        counts['queries'] += 1
        f, _ = R.flat(trees); body = f; bound = []
        while body[0] == 'ex': bound.append(body[1]); body = body[2]
        lo = {v: R.evaluator(R.ell(trees[v], v, itertools.count(1))) for v in V}
        up = {v: R.evaluator(R.upp(trees[v], v, itertools.count(1))) for v in V}
        for g, equal in ((f, False), (exists(bound, conj(body, ('eq', 'x1', 'x2'))), True)):
            L = lower(g, set(V), R.SCHEMA); U = upper(g, R.SCHEMA, set(V))
            for A in R.sample_sets(rnd, per_query, most=4):
                for image in itertools.product(A, repeat=2):
                    alpha = dict(zip(V, image))
                    for classes in partitions(V, alpha):
                        counts['models'] += 1
                        same = len(classes) == 1
                        l0 = all(lo[v](A, {v: alpha[v]}) for v in V) and (same or not equal)
                        u0 = all(up[v](A, {v: alpha[v]}) for v in V) and (same or not equal)
                        db, s = canonical(A, alpha, classes)
                        assert holds(L, db, s) == l0 and holds(U, db, s) == u0
                        if l0: continue
                        counts['outside'] += 1
                        if equal and not same: continue             # the equality fails in the abstract model
                        v = next(v for v in V if not lo[v](A, {v: alpha[v]})); w = V[1 - V.index(v)]
                        db, s0 = R.path_db(R.refutation(trees[v], alpha[v], A), A)
                        other = s0 if same else sorted(A).index(alpha[w])  # the same element, or a spare
                        assert satisfies_schema(db, R.SCHEMA) and set(db[0]) == set(A)
                        assert db[0][s0] == alpha[v] and db[0][other] == alpha[w] and s0 not in R.sat(trees[v], db)
    return counts

def union_db(paths, A):
    """The path database for several refutation paths that start at one atom: a spare element
    for every atom in A, one element s for the common start, and the further elements of every
    path.  None if two paths enter the same extensional through the same column at s."""
    atoms = sorted(A) + [paths[0][0][0]]; s0 = len(A); rules = []; entries = set()
    for path in paths:
        if len(path) == 1: continue                         # the query fails at the atom itself
        if (path[0][1], path[0][2]) in entries: return None
        entries.add((path[0][1], path[0][2])); here = s0
        for k, node in enumerate(path[:-1]):
            atoms.append(path[k + 1][0])
            rules.append((node[1], node[2], here, node[3], len(atoms) - 1)); here = len(atoms) - 1
    keep = lambda e, t: all(t[j] != a or t[l] == b for e2, j, a, l, b in rules if e2 == e)
    return (atoms, {e: {t for t in itertools.product(*R.columns(atoms, e)) if keep(e, t)} for e in R.SCHEMA}, {}), s0

def entries(tree):
    return {(e, j) for e, j, _ in tree[1]}

def check_disjunction(rnd, props, n, per_query, apart):
    counts = dict(queries=0, models=0, outside=0, refuted=0, not_applicable=0)
    while counts['queries'] < n:
        trees = [R.random_root(rnd, props, forward=True, depth=2, least=1) for _ in range(rnd.choice((2, 2, 3)))]
        if any(R.size(t) > 3 for t in trees): continue
        disjoint = all(not (entries(s) & entries(t)) for s, t in itertools.combinations(trees, 2))
        if disjoint != apart: continue
        counts['queries'] += 1
        count = itertools.count(1); f = BOT
        for t in trees: f = disj(f, R.nested(t, 'x', count))
        L = R.evaluator(lower(f, {'x'}, R.SCHEMA)); los = [R.evaluator(R.ell(t, 'x', itertools.count(1))) for t in trees]
        for A in R.sample_sets(rnd, per_query):
            for beta in A:
                counts['models'] += 1
                value = any(lo(A, {'x': beta}) for lo in los)
                assert L(A, {'x': beta}) == value
                if value: continue
                counts['outside'] += 1
                built = union_db([R.refutation(t, beta, A) for t in trees], A)
                if built is None:
                    assert not apart; counts['not_applicable'] += 1; continue
                db, s0 = built
                assert satisfies_schema(db, R.SCHEMA) and set(db[0]) == set(A) and db[0][s0] == beta
                assert all(s0 not in R.sat(t, db) for t in trees)
                counts['refuted'] += 1
    return counts

def check_negation(rnd, props, n, per_query):
    counts = dict(queries=0, models=0, upper=0, lower=0)
    while counts['queries'] < n:
        tree = R.random_root(rnd, props, forward=True, depth=2, least=1)
        if R.size(tree) > 3: continue
        counts['queries'] += 1
        lo = R.evaluator(R.ell(tree, 'x', itertools.count(1))); up = R.evaluator(R.upp(tree, 'x', itertools.count(1)))
        forms = [('not', R.nested(tree, 'x', itertools.count(1))), ('not', R.flat({'x': tree}, rnd)[0])]
        types = [(upper(f, R.SCHEMA, {'x'}), lower(f, {'x'}, R.SCHEMA)) for f in forms]
        for A in R.sample_sets(rnd, per_query):
            for beta in A:
                counts['models'] += 1
                may_not = not lo(A, {'x': beta}); must_not = not up(A, {'x': beta})
                for U, L in types:
                    assert R.value_slow(U, A, {'x': beta}) == may_not and R.value_slow(L, A, {'x': beta}) == must_not
                counts['upper'] += may_not; counts['lower'] += must_not
    return counts

def check_hypothesis(rnd, props, n):
    counts = dict(queries=0, sets=0, models=0, elements=0)
    while counts['queries'] < n:
        tree = R.random_root(rnd, props, forward=False, least=1)
        T, rest = R.nodes(tree)
        found = False
        for _ in range(12):
            A = set(R.sample_sets(rnd, 1, most=6)[0])
            A -= {beta for beta in A for u, Tw in rest if (u >> beta) & 1 and not (Tw >> beta) & 1}
            if not A or not R.admissible(A): continue
            found = True; counts['sets'] += 1
            lo = R.evaluator(R.ell(tree, 'x', itertools.count(1))); up = R.evaluator(R.upp(tree, 'x', itertools.count(1)))
            for beta in A:
                counts['models'] += 1
                assert lo(A, {'x': beta}) == up(A, {'x': beta}) == bool((T >> beta) & 1)
            for _ in range(3):
                db = random_database(rnd, R.SCHEMA, max_copies=3, inhabited=sorted(A))
                ok = R.sat(tree, db)
                assert all((d in ok) == bool((T >> db[0][d]) & 1) for d in range(len(db[0])))
                counts['elements'] += len(db[0])
        counts['queries'] += found
    return counts

def check_examples(rnd, nm):
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); S = R.SCHEMA; sets = R.all_sets()
    models = [(A, beta) for A in sets for beta in A]
    line = lambda name, f, V: print(f"     {name}   {show(f, nm)}\n       L = {show(lower(f, set(V), S), nm)}\n       U = {show(upper(f, S, set(V)), nm)}")
    print("  6. examples; e has the column types (a, b) and f has (c, a)")

    # rung 3: the database chooses the disjunct
    f = disj(('ex', 'y', conj(('ext', 'e', ('x', 'y')), ('lit', 'y', c))), ('ex', 'v', conj(('ext', 'e', ('x', 'v')), ('lit', 'v', W.neg(c)))))
    merged = ('ex', 'y', conj(('ext', 'e', ('x', 'y')), disj(('lit', 'y', c), ('lit', 'y', W.neg(c)))))
    line('disjunction', f, 'x'); line('merged', merged, 'x')
    L = R.evaluator(lower(f, {'x'}, S)); M = R.evaluator(lower(merged, {'x'}, S)); best = R.evaluator(('lit', 'x', a))
    assert all(M(A, {'x': beta}) == best(A, {'x': beta}) for A, beta in models)
    gap = sum(best(A, {'x': beta}) and not L(A, {'x': beta}) for A, beta in models)
    for _ in range(300):
        db = None
        while db is None: db = random_database(rnd, S, max_atoms=4, max_copies=3)
        assert all(holds(f, db, {'x': d}) == bool((a >> db[0][d]) & 1) for d in range(len(db[0])))
    print(f"       the program is equivalent to a(x) in 300 random databases; a(x) holds and L fails in {gap} of the {len(models)} abstract models")
    assert gap > 0

    # rung 4: equalities
    line('solved equality', ('ex', 'y', conj(('lit', 'y', c), ('eq', 'x', 'y'))), 'x')
    rep = distinct(('ext', 'e', ('x', 'x')))
    line('repeated argument', rep, 'x'); line('the same, hidden', ('ex', 'x', rep), '')
    for A in sets:
        db = R.product_db(A, 2, lambda e, t: e != 'e' or t[0] != t[1])
        assert satisfies_schema(db, S) and not any(holds(rep, db, {'x': d}) for d in range(len(db[0])))
    join = ('ex', 'z', conj(('ext', 'e', ('x', 'z')), ('ext', 'e', ('y', 'z'))))
    line('join on a witness', join, 'xy')
    assert lower(join, {'x', 'y'}, S) == BOT
    n = 0
    for A in sets:
        two = R.product_db(A, 2, lambda e, t: len({d % 2 for d in t}) == 1)
        assert satisfies_schema(two, S)
        for d in range(0, len(two[0]), 2):
            for d2 in range(1, len(two[0]), 2):
                assert not holds(join, two, {'x': d, 'y': d2}); n += 1
    for _ in range(300):
        db = None
        while db is None: db = random_database(rnd, S, max_atoms=4, max_copies=3)
        assert all(holds(join, db, {'x': d, 'y': d}) for d in range(len(db[0])) if (a >> db[0][d]) & 1)
    print(f"       a(x) & x = y is a lower type of the join in 300 random databases, and the join fails at all {n} pairs of elements in different copies")

    # rung 5: a recursion through a witness
    reach = ('def', 'r', ('p',), disj(('lit', 'p', c), ('ex', 'q', conj(('ext', 'e', ('p', 'q')), ('rel', 'r', ('q',))))), ('rel', 'r', ('x',)))
    unfolded = disj(('lit', 'x', c), ('ex', 'u', conj(('ext', 'e', ('x', 'u')), ('def', 'r', ('p',), reach[3], ('rel', 'r', ('u',))))))
    line('recursion', reach, 'x'); line('unfolded once', unfolded, 'x')
    L1 = lower(reach, {'x'}, S); L2 = lower(unfolded, {'x'}, S)
    gap = sum(R.value_slow(L2, A, {'x': beta}) and not R.value_slow(L1, A, {'x': beta}) for A, beta in models)
    outside = 0
    for A, beta in models:
        if R.value_slow(L2, A, {'x': beta}): continue
        outside += 1                            # s has one successor, which is its own only successor
        b1 = min(x for x in A if (b >> x) & 1 and not (c >> x) & 1) if (a >> beta) & 1 else None
        atoms = sorted(A) + [beta] + ([b1] if b1 is not None else []); s = len(A)
        db = (atoms, {e: set(itertools.product(*R.columns(atoms, e))) for e in S}, {})
        if b1 is not None: db[1]['e'] = {p for p in db[1]['e'] if p[0] not in (s, s + 1) or p[1] == s + 1}
        assert satisfies_schema(db, S) and set(db[0]) == set(A) and not holds(reach, db, {'x': s})
    print(f"       the lower type of the unfolded program holds and that of the program fails in {gap} abstract models;")
    print(f"       each of the {outside} abstract models outside the former is refuted by a database")
    assert gap > 0

    # rung 6: negation
    line('negated column atom', ('not', ('ex', 'y', ('ext', 'e', ('x', 'y')))), 'x')
    line('negated join', conj(('lit', 'x', a), ('not', ('ex', 'y', conj(('ext', 'e', ('x', 'y')), ('lit', 'y', c))))), 'x')
    back = ('not', exists(['y', 'v'], conj_all([('ext', 'e', ('x', 'y')), ('ext', 'e', ('v', 'y')), ('lit', 'v', c)])))
    line('negated backward step', back, 'x')
    U = upper(back, S, {'x'}); best = ('lit', 'x', W.neg(a & c))
    assert all(R.value_slow(U, A, {'x': beta}) or not R.value_slow(best, A, {'x': beta}) for A, beta in models)
    gap = sum(R.value_slow(U, A, {'x': beta}) and not R.value_slow(best, A, {'x': beta}) for A, beta in models)
    print(f"       the upper type holds and ~(a & c)(x) fails in {gap} of the {len(models)} abstract models")
    assert gap > 0

def check_noncompositional(nm):
    """Proposition 9, with the extensionals e and g of the same column types (a, b)."""
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); S = R.SCHEMA; sets = R.all_sets()
    t1 = ((), (('e', 0, (((c,), ()),)),))                               # ex y. (e(x,y) & c(y))
    t2 = ((), (('e', 0, (((c,), ()),)), ('g', 0, (((c,), ()),))))       # ... & ex y'. (g(x,y') & c(y'))
    t3 = ((), (('e', 0, (((W.neg(c),), ()),)),))                         # ex v. (e(x,v) & ~c(v))
    lo = [R.evaluator(R.ell(t, 'x', itertools.count(1))) for t in (t1, t2, t3)]; top = R.evaluator(('lit', 'x', a))
    same = differ = refuted = 0
    for A in sets:
        for beta in A:
            m = {'x': beta}
            assert lo[0](A, m) == lo[1](A, m); same += 1               # must(t1) = must(t2), by Theorem 2
            if not top(A, m) or lo[1](A, m) or lo[2](A, m): continue
            differ += 1                                                 # t1 or t3 must hold here; t2 or t3 need not
            p2 = [(beta, 'g', 0, 1), (min(x for x in A if (b >> x) & 1 and not (c >> x) & 1),)]
            p3 = [(beta, 'e', 0, 1), (min(x for x in A if (b >> x) & 1 and (c >> x) & 1),)]
            db, s0 = union_db([p2, p3], A)
            assert satisfies_schema(db, S) and s0 not in R.sat(t2, db) and s0 not in R.sat(t3, db); refuted += 1
    print(f"  7. Proposition 9: {same} abstract models, the two programs have the same best lower type; in {differ} of them the first "
          f"disjunction must hold and the second is refuted by a database")
    assert refuted == differ
    assert differ > 0

def check_witness_quantifier(rnd, props, n):
    """Definition 6: the universal quantifier of a witness term over an inner type with
    relation atoms and equalities that do not contain its variables is the conjunction, over
    the atoms for these variables, of 'one of the atoms is not inhabited, or the inner type
    with its literals on these variables decided'."""
    W = ttc.W; atoms = range(1 << len(W.sym)); cases = true = 0
    def inner(depth, Y):
        if depth == 0 or rnd.random() < 0.3:
            kind = rnd.randrange(4)
            if kind < 2: return ('lit', rnd.choice(Y), rnd.choice(props))
            if kind == 2: return ('rel', 'r', (rnd.choice(['x', 'v']),))
            return ('eq', 'x', 'v')
        return (rnd.choice(['and', 'or']), inner(depth - 1, Y), inner(depth - 1, Y))
    def decide(f, beta):
        if f[0] == 'lit' and f[1] in beta: return TOP if (f[2] >> beta[f[1]]) & 1 else BOT
        if f[0] in ('and', 'or'): return (f[0], decide(f[1], beta), decide(f[2], beta))
        return f
    for _ in range(n):
        Y = ['y1', 'y2'][:rnd.randrange(1, 3)]; u = {y: rnd.choice(props) for y in Y}
        chi = inner(3, Y); premise = conj_all([('lit', y, u[y]) for y in Y])
        left = forall(Y, ('or', ('not', premise), chi)); right = TOP
        for choice in itertools.product(*[[b for b in atoms if (u[y] >> b) & 1] for y in Y]):
            inhabited = conj_all([('ex', 'z', ('lit', 'z', 1 << b)) for b in choice])
            right = ('and', right, ('or', ('not', inhabited), decide(chi, dict(zip(Y, choice)))))
        db = None
        while db is None: db = random_database(rnd, R.SCHEMA, max_atoms=4, max_copies=2)
        D = range(len(db[0])); rho = {'r': frozenset((d,) for d in D if rnd.random() < 0.5)}
        for x in D:
            for v in D:
                value = holds(left, db, {'x': x, 'v': v}, rho)
                assert value == holds(right, db, {'x': x, 'v': v}, rho); cases += 1; true += value
    return cases, true

def main():
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    R.SCHEMA = {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}; rnd = random.Random(2027)
    print(f"schema e(a,b), f(c,a), g(b,c,a): {len(R.all_sets())} admissible sets of atoms")
    for rung, features in ((3, {'or'}), (4, {'or', 'eq'}), (5, {'or', 'eq', 'def'})):
        r = check_upper(rnd, props, 300, features, 4)
        print(f"  1. rung {rung}, upper type best: {r['programs']} programs ({r['disjunction']} with a disjunction, {r['equality']} with an equality, "
              f"{r['definition']} with a definition), {r['pairs']} pairs of a program and a set V, {r['models']} abstract models; "
              f"the upper type holds in {r['hold']}, exactly where the projection holds in the canonical database")
    r = check_equal_roots(rnd, props, 200, 4)
    print(f"  2. rung 4, two forward tree queries with and without the equality of their roots: {r['queries']} pairs, {r['models']} abstract models "
          f"with equalities, calculus = closed forms; all {r['outside']} models outside the lower type refuted")
    r = check_disjunction(rnd, props, 400, 8, apart=True)
    print(f"  3. disjunctions of forward tree queries with different entries at the root: {r['queries']} disjunctions, {r['models']} abstract models, "
          f"L = disjunction of the closed forms; all {r['outside']} models outside it refuted by the union of the path databases")
    assert r['refuted'] == r['outside']
    r = check_disjunction(rnd, props, 400, 8, apart=False)
    print(f"     with a common entry at the root: {r['queries']} disjunctions, {r['outside']} models outside L; refuted {r['refuted']}, "
          f"construction not applicable {r['not_applicable']}")
    r = check_negation(rnd, props, 400, 8)
    print(f"  4. negated forward tree queries: {r['queries']} queries, nested and flat, {r['models']} abstract models; upper type = not l(tree) "
          f"(holds in {r['upper']}), lower type = not u(tree) (holds in {r['lower']})")
    r = check_hypothesis(rnd, props, 300)
    print(f"  5. foreign keys as a hypothesis: {r['queries']} tree queries, {r['sets']} sets of atoms that satisfy the hypothesis, "
          f"{r['models']} abstract models and {r['elements']} elements of random databases; query = closed forms = type of the root")
    check_examples(rnd, nm)
    R.SCHEMA = {'e': (a, b), 'f': (c, a), 'g': (a, b)}
    print(f"schema e(a,b), f(c,a), g(a,b): {len(R.all_sets())} admissible sets of atoms")
    check_noncompositional(nm)
    cases, true = check_witness_quantifier(rnd, props, 400)
    print(f"  8. Definition 6, the quantifier of a witness term as a conjunction over atoms: 400 inner types with relation atoms "
          f"and equalities, {cases} assignments in random databases, the two forms agree (true in {true})")
    print("all assertions passed")

if __name__ == '__main__':
    main()

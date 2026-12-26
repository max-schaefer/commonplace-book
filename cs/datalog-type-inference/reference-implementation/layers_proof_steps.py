"""Checks for the layered account "Upper and lower types for Datalog, in layers": the steps of
those proofs of rungs 2 and 4 to 6 that the other scripts take as given.  Each check carries
out the construction of a proof on random instances and asserts what the proof says about it.

With the first schema of layers_rungs_0_to_2.py:

 1. Lemma 8 (types with equalities).  (a) A random type, built from literals, equalities and
    simple types by conjunction, disjunction and existential quantification, has one truth
    value on all pairs of a database and an assignment with the same abstract model, among
    random databases and the canonical one.  (b) The construction of the proof: identifying
    the values of two variables with the same atom gives a database with the same inhabited
    atoms in which the type still holds if it held, and a simple type has the same value
    before and after.  (c) The formula of the proof for an abstract model m holds in exactly
    the abstract models above m, among all abstract models over two variables.
 2. Lemma 9 (the canonical database).  (a) For random programs of rungs 4 and 5 and sets V of
    their free variables: the canonical database of the abstract model of a database and an
    assignment is a database with that abstract model, and the projection holds there if it
    holds in the database.  (b) For may: if the projection holds in the canonical database of
    m, it holds in that of every m' above m.  For must, the construction of the proof: from a
    database and an assignment with the abstract model m', and m below m', the database of the
    pairs (d, K) is a database, its assignment has the abstract model m, and the projection
    holds in the given database if it holds in the new one.
 3. Lemma 10 (negation).  For random programs with negation, with all free variables visible,
    and a pool of databases and assignments grouped by their abstract models: the negated
    program holds at all members of a group iff the program holds at none, and at some member
    iff the program fails at some.  The negation is evaluated as a program of its own.
 4. The three facts about forests that the proof of Theorem 3 uses, on random forests: a path
    rises and then falls; a walk that never goes back along its last edge visits nothing
    twice; subtrees that meet pairwise have a common vertex.

With the schema e(a, a) of Theorem 7:

 5. The steps of the reduction that follow the simulation of the machine on the integers.
    Programs without negation are preserved under maps that preserve atoms, extensionals and
    equalities: for random programs of rung 5, under the map that identifies two elements of
    one atom (this part uses the first schema).  For every element d of a in a random finite
    database, a segment of the integers is mapped into the database with 0 at d, and every
    configuration that the program of the proof derives on the segment at 0 is derived in the
    database at d, in the image.  For the two machines that halt, the program holds at every
    element of a.  The rules and machines are those of addendum3_recursion_limits.py.

Every statement is an assertion; the counts are printed.
"""
import itertools, random
import ttc
from ttc import World
from two_sided import (holds, projection_holds, random_database, satisfies_schema, abstract, distinct, fv,
                       conj_all, TOP)
import layers_rungs_0_to_2 as R
import layers_rungs_3_to_7 as L
import addendum3_recursion_limits as M

# ---------- abstract models ----------

def classes_of(V, model):
    """The classes of equal variables of an abstract model, as `L.canonical` wants them."""
    cls = {}
    for v, j in zip(V, model[1]): cls.setdefault(j, []).append(v)
    return [tuple(c) for c in cls.values()]

def canonical_of(V, model):
    return L.canonical(tuple(sorted(model[2])), dict(zip(V, model[0])), classes_of(V, model))

def databases(rnd, A, n):
    res = []
    while len(res) < n:
        db = random_database(rnd, R.SCHEMA, max_copies=2, inhabited=list(A))
        if db is not None: res.append(db)
    return res

def identify(db, d1, d2):
    """The database in which the element d2 is identified with d1, and the map onto it."""
    h = {d: (d if d < d2 else d - 1) for d in range(len(db[0]))}; h[d2] = h[d1]
    atoms = [a for d, a in enumerate(db[0]) if d != d2]
    return (atoms, {e: {tuple(h[d] for d in t) for t in ts} for e, ts in db[1].items()}, {}), h

# ---------- 1. Lemma 8 ----------

def simple(rnd, depth, scope, props, names):
    r = rnd.random()
    if depth == 0 or r < 0.3: return ('lit', rnd.choice(scope), rnd.choice(props))
    if r < 0.5: return (rnd.choice(['and', 'or']), simple(rnd, depth - 1, scope, props, names), simple(rnd, depth - 1, scope, props, names))
    if r < 0.65: return ('not', simple(rnd, depth - 1, scope, props, names))
    z = f"z{next(names)}"
    return (rnd.choice(['ex', 'all']), z, simple(rnd, depth - 1, scope + [z], props, names))

def eq_type(rnd, depth, scope, props, names):
    r = rnd.random()
    if depth == 0 or r < 0.3:
        if r < 0.12 and len(scope) > 1: return ('eq',) + tuple(rnd.sample(scope, 2))
        return simple(rnd, 2, scope, props, names)
    if r < 0.75: return (rnd.choice(['and', 'or']), eq_type(rnd, depth - 1, scope, props, names), eq_type(rnd, depth - 1, scope, props, names))
    z = f"z{next(names)}"
    return ('ex', z, eq_type(rnd, depth - 1, scope + [z], props, names))

def check_types(rnd, props, n):
    V = ['x', 'y']; c = dict(types=0, cases=0, models=0, repeated=0, pairs=0, identified=0, kept=0, simple=0)
    for _ in range(n):
        t = eq_type(rnd, 3, V, props, itertools.count(1)); u = simple(rnd, 3, V, props, itertools.count(1))
        c['types'] += 1; value = {}; seen = {}
        for A in R.sample_sets(rnd, 2, most=3):
            for db in databases(rnd, A, 3):
                D = range(len(db[0]))
                for dx in D:
                    for dy in D:
                        s = {'x': dx, 'y': dy}; m = abstract(db, s, V); c['cases'] += 1
                        v = holds(t, db, s)
                        if m not in value:                                   # (a), with the canonical database
                            cdb, cs = canonical_of(V, m)
                            assert satisfies_schema(cdb, R.SCHEMA) and abstract(cdb, cs, V) == m
                            value[m] = holds(t, cdb, cs); seen[m] = 0
                        assert value[m] == v; seen[m] += 1
                        if dx != dy and db[0][dx] == db[0][dy]:              # (b), the construction of the proof
                            q, h = identify(db, dx, dy); sq = {'x': h[dx], 'y': h[dy]}; c['identified'] += 1
                            assert satisfies_schema(q, R.SCHEMA) and set(q[0]) == set(db[0])
                            assert abstract(q, sq, V) == (m[0], (0, 0), m[2])
                            assert not v or holds(t, q, sq)
                            assert holds(u, db, s) == holds(u, q, sq); c['simple'] += 1
                            c['kept'] += v
        for m in value:                                                      # (b), on the abstract models
            if m[1] == (0, 1) and m[0][0] == m[0][1]:
                up = (m[0], (0, 0), m[2])
                if up in value:
                    c['pairs'] += 1; assert not value[m] or value[up]
        c['models'] += len(value); c['repeated'] += sum(1 for m in seen if seen[m] > 1)
    return c

def check_definable(rnd, n):
    """Lemma 8(c): the formula for (alpha, epsilon, A) holds exactly in the abstract models
    with the same alpha and A and a coarser epsilon."""
    V = ['x', 'y']; W = ttc.W; sets = R.all_sets(); c = dict(formulas=0, models=0, above=0)
    models = [(A, alpha, cl) for A in sets for image in itertools.product(A, repeat=2)
              for alpha in [dict(zip(V, image))] for cl in L.partitions(V, alpha)]
    for _ in range(n):
        A, alpha, cl = rnd.choice(models); c['formulas'] += 1
        f = conj_all([('lit', v, 1 << alpha[v]) for v in V] + [('ex', 'z', ('lit', 'z', 1 << b)) for b in A]
                     + [('all', 'z', ('lit', 'z', sum(1 << b for b in A)))]
                     + [('eq', k[0], w) for k in cl for w in k[1:]])
        for A2, alpha2, cl2 in models:
            db, s = L.canonical(A2, alpha2, cl2); c['models'] += 1
            above = A2 == A and alpha2 == alpha and (len(cl2) == 1 or len(cl) == 2)
            assert holds(f, db, s) == above; c['above'] += above
    return c

# ---------- 2. Lemma 9 ----------

def split(db, s, V, parts):
    """The database of the proof of Lemma 9(b): the elements (d, K) for a class K in `parts`
    or one further index, with the assignment that sends v to (s(v), the class of v)."""
    n = len(db[0]); copies = len(parts) + 1
    atoms = [db[0][d] for d in range(n) for _ in range(copies)]
    rels = {e: {tuple(d * copies + k for d, k in zip(t, ks)) for t in ts for ks in itertools.product(range(copies), repeat=len(t))}
            for e, ts in db[1].items()}
    s2 = {v: s[v] * copies + next(i for i, K in enumerate(parts) if v in K) for v in V}
    return (atoms, rels, {}), s2

def check_canonical(rnd, props, n, features):
    c = dict(programs=0, cases=0, hold=0, above=0, above_hold=0, split=0, split_hold=0)
    while c['programs'] < n:
        f = distinct(L.program(rnd, 3, ['x', 'y'], {}, itertools.count(1), props, features))
        free = sorted(fv(f))
        if not free: continue
        c['programs'] += 1
        for k in range(1, len(free) + 1):
            for V in map(list, itertools.combinations(free, k)):
                for A in R.sample_sets(rnd, 1, most=3):
                    db = databases(rnd, A, 1)[0]; D = range(len(db[0]))
                    for image in itertools.product(D, repeat=k):
                        s = dict(zip(V, image)); m = abstract(db, s, V); c['cases'] += 1
                        truth = projection_holds(f, V, db, s)
                        cdb, cs = canonical_of(V, m)                         # (a)
                        assert satisfies_schema(cdb, R.SCHEMA) and abstract(cdb, cs, V) == m
                        ctruth = projection_holds(f, V, cdb, cs)
                        assert not truth or ctruth; c['hold'] += truth
                        if k == 2 and image[0] == image[1]:
                            low = (m[0], (0, 1), m[2])                       # (b): the abstract model below m
                            ldb, ls = canonical_of(V, low); c['above'] += 1
                            lt = projection_holds(f, V, ldb, ls)
                            assert not lt or ctruth; c['above_hold'] += lt
                            sdb, ss = split(db, s, V, [(V[0],), (V[1],)]); c['split'] += 1
                            assert satisfies_schema(sdb, R.SCHEMA) and abstract(sdb, ss, V) == low
                            st = projection_holds(f, V, sdb, ss)
                            assert not st or truth; c['split_hold'] += st
                        sdb, ss = split(db, s, V, classes_of(V, m)); c['split'] += 1   # the same abstract model
                        assert satisfies_schema(sdb, R.SCHEMA) and abstract(sdb, ss, V) == m
                        st = projection_holds(f, V, sdb, ss)
                        assert not st or truth; c['split_hold'] += st
    return c

# ---------- 3. Lemma 10 ----------

def with_negation(rnd, depth, scope, props, names):
    r = rnd.random()
    if depth == 0 or r < 0.25:
        if r < 0.12:
            e = rnd.choice(sorted(R.SCHEMA)); return ('ext', e, tuple(rnd.choice(scope) for _ in R.SCHEMA[e]))
        if r < 0.16: return ('eq', rnd.choice(scope), rnd.choice(scope))
        return ('lit', rnd.choice(scope), rnd.choice(props))
    sub = lambda scope: with_negation(rnd, depth - 1, scope, props, names)
    if r < 0.5: return ('and', sub(scope), sub(scope))
    if r < 0.62: return ('or', sub(scope), sub(scope))
    if r < 0.8: return ('not', sub(scope))
    y = f"y{next(names)}"
    return ('ex', y, sub(scope + [y]))

def check_negation(rnd, props, n):
    c = dict(programs=0, groups=0, must_not=0, may_not=0, cases=0)
    while c['programs'] < n:
        f = distinct(with_negation(rnd, 3, ['x', 'y'], props, itertools.count(1))); V = sorted(fv(f))
        if not V: continue
        c['programs'] += 1; pos = {}; neg = {}
        for A in R.sample_sets(rnd, 2, most=3):
            for db in databases(rnd, A, 3):
                for image in itertools.product(range(len(db[0])), repeat=len(V)):
                    s = dict(zip(V, image)); m = abstract(db, s, V); c['cases'] += 1
                    pos.setdefault(m, []).append(holds(f, db, s))
                    neg.setdefault(m, []).append(holds(('not', f), db, s))
        for m in pos:
            c['groups'] += 1
            assert all(neg[m]) == (not any(pos[m])) and any(neg[m]) == (not all(pos[m]))
            c['must_not'] += all(neg[m]); c['may_not'] += any(neg[m])
    return c

# ---------- 4. forests ----------

def check_forests(rnd, n):
    c = dict(forests=0, paths=0, walks=0, families=0, meeting=0)
    for _ in range(n):
        size = rnd.randrange(2, 11); parent = [None] * size
        for v in range(1, size):
            if rnd.random() < 0.85: parent[v] = rnd.randrange(v)
        depth = [0] * size
        for v in range(1, size):
            if parent[v] is not None: depth[v] = depth[parent[v]] + 1
        nb = {v: set() for v in range(size)}
        for v in range(size):
            if parent[v] is not None: nb[v].add(parent[v]); nb[parent[v]].add(v)
        c['forests'] += 1
        def walks(walk):                                 # all walks that never go back along their last edge
            c['walks'] += 1
            assert len(set(walk)) == len(walk)           # ... visit nothing twice
            d = [depth[v] for v in walk]; top = d.index(min(d)); c['paths'] += 1
            assert all(d[i] > d[i + 1] for i in range(top)) and all(d[i] < d[i + 1] for i in range(top, len(d) - 1))
            for w in nb[walk[-1]]:
                if len(walk) < 2 or w != walk[-2]: walks(walk + [w])
        for v in range(size): walks([v])
        tree = [v for v in range(size) if any(u == 0 for u in ancestors(parent, v))]
        for _ in range(20):                              # subtrees of the tree of vertex 0
            family = [subtree(rnd, nb, tree) for _ in range(rnd.randrange(2, 5))]; c['families'] += 1
            if all(P & Q for P in family for Q in family):
                c['meeting'] += 1; assert set.intersection(*family)
    return c

def ancestors(parent, v):
    while v is not None:
        yield v; v = parent[v]

def subtree(rnd, nb, tree):
    P = {rnd.choice(tree)}
    for _ in range(rnd.randrange(len(tree))):
        border = sorted({w for v in P for w in nb[v]} - P)
        if border: P.add(rnd.choice(border))
    return P

# ---------- 5. Theorem 7 ----------

def check_preserved(rnd, props, n):
    c = dict(programs=0, cases=0, hold=0)
    while c['programs'] < n:
        f = distinct(L.program(rnd, 3, ['x', 'y'], {}, itertools.count(1), props, {'or', 'eq', 'def'}))
        V = sorted(fv(f))
        if not V: continue
        c['programs'] += 1
        for A in R.sample_sets(rnd, 2, most=3):
            db = databases(rnd, A, 1)[0]; D = range(len(db[0]))
            pairs = [(d1, d2) for d1 in D for d2 in D if d1 < d2 and db[0][d1] == db[0][d2]]
            if not pairs: continue
            q, h = identify(db, *rnd.choice(pairs))
            assert satisfies_schema(q, R.SCHEMA)
            for image in itertools.product(D, repeat=len(V)):
                s = dict(zip(V, image)); c['cases'] += 1
                if holds(f, db, s):
                    c['hold'] += 1; assert holds(f, q, {v: h[d] for v, d in s.items()})
    return c

def check_reduction(rnd, n, length=8):
    a = ttc.W.sym['a']; S = {'e': (a, a)}
    chain = {'a': {(i,) for i in range(-length, length + 1)}, 'e': {(i, i + 1) for i in range(-length, length)}}
    derived = {name: M.least_model(M.rules(machine), chain) for name, machine in M.MACHINES.items()}
    halts = {name: M.simulate(machine, 10 ** 6)[1] for name, machine in M.MACHINES.items()}
    for name in M.MACHINES: assert ((0,) in derived[name].get('halt', ())) == halts[name]
    c = dict(dbs=0, elements=0, configurations=0, halting=0, others=0, others_hold=0)
    while c['dbs'] < n:
        db = random_database(rnd, S, max_atoms=2, max_copies=4)
        if db is None: continue
        assert satisfies_schema(db, S); c['dbs'] += 1
        A = [d for d in range(len(db[0])) if (a >> db[0][d]) & 1]; e = db[1]['e']
        facts = {'a': {(d,) for d in A}, 'e': set(e)}
        model = {name: M.least_model(M.rules(machine), facts) for name, machine in M.MACHINES.items()}
        for d in A:
            c['elements'] += 1; h = {0: d}
            for i in range(length):                      # every element of a has a successor and a predecessor in a
                h[i + 1] = rnd.choice(sorted(t[1] for t in e if t[0] == h[i]))
                h[-i - 1] = rnd.choice(sorted(t[0] for t in e if t[1] == h[-i]))
            assert all(h[i] in A for i in h) and all((h[i], h[i + 1]) in e for i in range(-length, length))
            for name in M.MACHINES:
                for t in derived[name].get('conf', ()):
                    if t[0] == 0:
                        c['configurations'] += 1; assert tuple(h[i] for i in t) in model[name]['conf']
                if halts[name]:
                    c['halting'] += 1; assert (d,) in model[name]['halt']
                else:
                    c['others'] += 1; c['others_hold'] += (d,) in model[name].get('halt', ())
    return c

def main():
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    R.SCHEMA = {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}; rnd = random.Random(2029)
    print(f"schema e(a,b), f(c,a), g(b,c,a): {len(R.all_sets())} admissible sets of atoms")
    r = check_types(rnd, props, 400)
    print(f"  1. Lemma 8(a): {r['types']} types with equalities, {r['cases']} pairs of a database and an assignment, {r['models']} abstract models, "
          f"{r['repeated']} of them met more than once; one truth value for every abstract model, that in the canonical database")
    print(f"     Lemma 8(b): {r['identified']} databases with the values of x and y identified, all databases with the same inhabited atoms; "
          f"the type held before in {r['kept']} and then also after; {r['simple']} simple types with the same value before and after; "
          f"{r['pairs']} pairs of abstract models m below m' with the type true in m' if in m")
    r = check_definable(rnd, 60)
    print(f"     Lemma 8(c): {r['formulas']} abstract models over two variables, each formula against all abstract models, {r['models']} evaluations; "
          f"true in {r['above']}, exactly the abstract models above")
    for rung, features in ((4, {'or', 'eq'}), (5, {'or', 'eq', 'def'})):
        r = check_canonical(rnd, props, 150, features)
        print(f"  2. Lemma 9, rung {rung}: {r['programs']} programs, {r['cases']} cases of a set V, a database and an assignment; (a) the projection "
              f"holds in {r['hold']} and then in the canonical database; (b) may: {r['above']} pairs of abstract models, the projection holds in the "
              f"canonical database of the lower one in {r['above_hold']} and then in that of the upper one; must: {r['split']} databases of pairs, all "
              f"databases with the abstract model asked for, the projection holds in {r['split_hold']} and then in the given database")
    r = check_negation(rnd, props, 400)
    print(f"  3. Lemma 10: {r['programs']} programs with negation, {r['cases']} pairs of a database and an assignment in {r['groups']} groups with one "
          f"abstract model; the negation holds throughout a group iff the program holds nowhere in it ({r['must_not']} groups), and somewhere iff "
          f"the program fails somewhere ({r['may_not']} groups)")
    r = check_forests(rnd, 400)
    print(f"  4. forests: {r['forests']} forests with up to 10 vertices, {r['walks']} walks that never go back, none visits a vertex twice and all "
          f"rise and then fall; {r['families']} families of subtrees, {r['meeting']} meet pairwise and have a common vertex")
    r = check_preserved(rnd, props, 300)
    print(f"  5. Theorem 7, preservation: {r['programs']} programs of rung 5, {r['cases']} assignments in databases in which two elements are then "
          f"identified; the program holds at {r['hold']} and then at the image")
    ttc.W = World(['a']); rnd = random.Random(2030)
    r = check_reduction(rnd, 300)
    print(f"schema e(a,a)")
    print(f"     Theorem 7, the map from the integers: {r['dbs']} finite databases, {r['elements']} elements of a, each the image of 0 under a map of "
          f"a segment of the integers; {r['configurations']} configurations derived on the segment are derived at the image; for the machines "
          f"that halt the program holds at the element in all {r['halting']} cases; for the others it holds in {r['others_hold']} of {r['others']} "
          f"cases, which finite databases allow")

if __name__ == "__main__":
    main()

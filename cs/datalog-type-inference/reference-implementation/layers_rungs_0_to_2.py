"""Checks for the layered account "Upper and lower types for Datalog, in layers", rungs 0 to 2:
conjunctive queries under the exact-fit schema.

Abstract models are coarse here: the atom of every visible variable and the set A of inhabited
atoms, without equalities.  A simple type is a formula over type literals with 'and', 'or',
'ex' and 'all'; its truth depends on the abstract model only, and `evaluator` evaluates it
there.  A set A is admissible if it satisfies Sigma_S: the column types of every extensional
are all inhabited in A or all empty.

A tree query is a pair (lits, steps).  lits is a tuple of type propositions that hold of the
root variable.  A step is a triple (e, j, subs): an atom of the extensional e that the root
enters through column j, with one tree query in subs for every other column, in the order of
the columns.  A tree query is forward if no tree query in it that hangs in column l of an atom
of e has a step at its root that enters e through the same column l.  Its closed forms are

    upp:  u(step) = u_j(x) and, for every other column l,  ex y. (u_l(y) and u(sub_l)(y))
    ell:  l(step) = u_j(x) and, for every other column l,  all y. (u_l(y) -> l(sub_l)(y))

The script checks, for the two schemas in `main`:

 1. the evaluator of tree queries and the evaluator of simple types that are used below,
    against the general evaluator of two_sided.py;
 2. rung 0 (Proposition 1): on programs that use one column of an atom at a time, the
    program, both closed forms and both types of the calculus agree in every database tried;
 3. rung 1 (Proposition 2): for one atom with a selection on every column and every set of
    visible columns, the types of the calculus against the types of the proposition on every
    abstract model, and that both are best: the product database for the upper type, and for
    the lower type two copies (two visible columns), the path database (one) or the database
    without a tuple that passes every selection (none);
 4. closed forms (Propositions 4 and 5): on random forests of tree queries rooted at the
    visible variables, in flat and in nested form, the types of the calculus against the
    conjunctions of the closed forms; and without a visible variable, the lower type against
    the disjunction of the closed forms from all roots;
 5. soundness (Theorem 1): l(tree) implies the query and the query implies u(tree), at every
    element of random databases;
 6. the upper type is best (Proposition 3): u(tree) holds in an abstract model exactly if the
    query holds in the product database; and both closed forms against their forms in
    Lemma 4, which speak about one node of the tree at a time;
 7. the lower type of a forward tree query is best (Theorem 2): for every abstract model
    outside l(tree), the path database is a database with that abstract model in which the
    query fails at the first element of the path; for tree queries that are not forward the
    same construction is counted, not required;
 8. two visible variables in one component (Lemma 3): the lower type of the calculus holds in
    no admissible abstract model, and the query fails in two disjoint copies of a database;
 9. queries without a visible variable in which no two atoms of one extensional share a
    variable in the same column, so that they are forward from every root: for every sampled
    set of atoms outside the lower type of the calculus, a search for a finite database in
    which the query fails.  By Theorem 3 of the document some database refutes the query, an
    infinite one in general (see layers_folding.py), and the script does not require the
    search to succeed;
10. the examples of the document, for the first schema, on all admissible sets of atoms: a
    selection and the chain of Example 1, chains of up to eight atoms with their path
    databases, the three places for a quantifier, the backward step of Example 2, the two
    siblings of Example 3, and a cycle.

Everything that the document states as checked, except item 9, is an assertion; the counts
are printed.
"""
import itertools, random
import ttc
from ttc import World
from pretty import namer
from two_sided import (lower, upper, holds, projection_holds, random_database, satisfies_schema,
                       conj, disj, conj_all, exists, forall, show, BOT)

MAX_ATOMS = 5           # atoms of the extensionals in a random tree query
CACHE = 200000          # entries that an evaluator of simple types keeps

# ---------- tree queries ----------

def size(tree):
    return sum(1 + sum(size(sub) for sub in subs) for _, _, subs in tree[1])

def is_forward(tree, enter=None):
    return all(enter != (e, j) and all(is_forward(sub, (e, l)) for l, sub in zip(others(e, j), subs))
               for e, j, subs in tree[1])

def others(e, j):
    return [l for l in range(len(SCHEMA[e])) if l != j]

def random_tree(rnd, props, depth, forward, enter=None):
    lits = tuple(rnd.sample(props, rnd.choice((0, 0, 1))))
    steps = []
    for _ in range(rnd.choice((0, 1, 1, 2)) if depth > 0 else 0):
        e = rnd.choice(sorted(SCHEMA)); j = rnd.randrange(len(SCHEMA[e]))
        if forward and enter == (e, j): continue
        steps.append((e, j, tuple(random_tree(rnd, props, depth - 1, forward, (e, l)) for l in others(e, j))))
    return lits, tuple(steps)

def random_root(rnd, props, forward, depth=3, least=0):
    """A random tree query with a literal or a step at the root, at least `least` and at most
    MAX_ATOMS atoms."""
    while True:
        tree = random_tree(rnd, props, depth, forward)
        if (tree[0] or tree[1]) and least <= size(tree) <= MAX_ATOMS: return tree

def flat(trees, rnd=None):
    """The flat conjunctive query 'ex (bound variables). (literals and atoms)' of a forest:
    trees maps every root variable to its tree query.  Also returns the atoms and the literals
    of every variable.  With rnd the conjuncts are shuffled."""
    conjs, bound, atoms, lits = [], [], [], {}
    count = itertools.count(1)
    def walk(tree, x):
        lits.setdefault(x, [])
        for t in tree[0]:
            conjs.append(('lit', x, t)); lits[x].append(t)
        for e, j, subs in tree[1]:
            it = iter(subs); args = []; below = []
            for i in range(len(SCHEMA[e])):
                if i == j: args.append(x); continue
                y = f"y{next(count)}"; bound.append(y); args.append(y); below.append((next(it), y))
            conjs.append(('ext', e, tuple(args))); atoms.append((e, tuple(args)))
            for sub, y in below: walk(sub, y)
    for x in sorted(trees): walk(trees[x], x)
    if rnd is not None: rnd.shuffle(conjs)
    return exists(bound, conj_all(conjs)), (atoms, lits)

def nested(tree, x, count):
    """The tree query as a nested formula: every step is 'ex ys. (atom and subtrees)'."""
    cs = [('lit', x, t) for t in tree[0]]
    for e, j, subs in tree[1]:
        it = iter(subs); args = []; inner = []; ys = []
        for i in range(len(SCHEMA[e])):
            if i == j: args.append(x); continue
            y = f"y{next(count)}"; ys.append(y); args.append(y); inner.append((next(it), y))
        cs.append(exists(ys, conj_all([('ext', e, tuple(args))] + [nested(sub, y, count) for sub, y in inner])))
    return conj_all(cs)

def reroot(hyper, v, came=None):
    """The tree query of the variable v in a tree of atoms and literals, away from the atom `came`."""
    atoms, lits = hyper; steps = []
    for idx, (e, args) in enumerate(atoms):
        if idx == came or v not in args: continue
        j = args.index(v)
        steps.append((e, j, tuple(reroot(hyper, y, idx) for y in args if y != v)))
    return tuple(lits[v]), tuple(steps)

def two_way_forward(hyper):
    """No two atoms of one extensional share a variable in the same column: the tree is forward
    from every root."""
    seen = set()
    for e, args in hyper[0]:
        for i, y in enumerate(args):
            if (e, i, y) in seen: return False
            seen.add((e, i, y))
    return True

def ell(tree, x, count):
    cs = [('lit', x, t) for t in tree[0]]
    for e, j, subs in tree[1]:
        cs.append(('lit', x, SCHEMA[e][j]))
        for l, sub in zip(others(e, j), subs):
            y = f"w{next(count)}"
            cs.append(forall([y], disj(('lit', y, ttc.W.neg(SCHEMA[e][l])), ell(sub, y, count))))
    return conj_all(cs)

def upp(tree, x, count):
    cs = [('lit', x, t) for t in tree[0]]
    for e, j, subs in tree[1]:
        cs.append(('lit', x, SCHEMA[e][j]))
        for l, sub in zip(others(e, j), subs):
            y = f"w{next(count)}"
            cs.append(exists([y], conj(('lit', y, SCHEMA[e][l]), upp(sub, y, count))))
    return conj_all(cs)

def nodes(tree):
    """(T, rest): the proposition T that the query asks of its root, which is the conjunction
    of its literals and of the types of the columns through which its steps enter; and for
    every other node the pair of the type of the column in which it hangs and the proposition
    asked of it."""
    T = ttc.W.top; rest = []
    for t in tree[0]: T &= t
    for e, j, subs in tree[1]:
        T &= SCHEMA[e][j]
        for l, sub in zip(others(e, j), subs):
            Tw, below = nodes(sub)
            rest.append((SCHEMA[e][l], Tw)); rest.extend(below)
    return T, rest

def sat(tree, db):
    """The set of elements of the database at which the tree query holds."""
    atoms, rels = db[0], db[1]
    res = {d for d in range(len(atoms)) if all((t >> atoms[d]) & 1 for t in tree[0])}
    for e, j, subs in tree[1]:
        below = [sat(sub, db) for sub in subs]
        res &= {t[j] for t in rels[e] if all(t[l] in ok for l, ok in zip(others(e, j), below))}
    return res

# ---------- abstract models ----------

def evaluator(f):
    """A function (A, alpha) -> truth of the simple type f in the abstract model (alpha, A),
    where alpha maps the free variables of f to atoms in A.  A simple type is evaluated in the
    structure whose elements are the atoms in A.  A block of quantifiers of one kind is taken
    apart first: 'ex' is distributed over the conjuncts that share none of its variables, and
    'all' over such disjuncts.  The types of the calculus share subformulas, so results are
    kept, for one set A at a time and up to CACHE entries."""
    free = {}; caches = {}
    def fvs(g):                       # the free variables, computed once for a shared subformula
        if id(g) not in free:
            if g[0] == 'lit': r = frozenset([g[1]])
            elif g[0] in ('and', 'or'): r = fvs(g[1]) | fvs(g[2])
            elif g[0] in ('ex', 'all'): r = fvs(g[2]) - {g[1]}
            else: r = frozenset()
            free[id(g)] = r
        return free[id(g)]
    def parts(g, kind):
        return parts(g[1], kind) + parts(g[2], kind) if g[0] == kind else [g]
    def ev(g, s, order, cache):
        kind = g[0]
        if kind == 'true': return True
        if kind == 'false': return False
        if kind == 'lit': return bool((g[2] >> s[g[1]]) & 1)
        key = (id(g), tuple(s[v] for v in sorted(fvs(g))))
        if key in cache: return cache[key]
        if kind == 'and': r = ev(g[1], s, order, cache) and ev(g[2], s, order, cache)
        elif kind == 'or': r = ev(g[1], s, order, cache) or ev(g[2], s, order, cache)
        elif kind in ('ex', 'all'):
            vs = []; body = g
            while body[0] == kind: vs.append(body[1]); body = body[2]
            r = block(kind == 'ex', vs, parts(body, 'and' if kind == 'ex' else 'or'), s, order, cache)
        else: raise ValueError(kind)
        if len(cache) < CACHE: cache[key] = r
        return r
    def block(ex, vs, ps, s, order, cache):
        """ex: some values of the variables vs make all of ps true.  Otherwise: all values of vs
        make one of ps true."""
        rest = []
        for p in ps:
            if not fvs(p).isdisjoint(vs): rest.append(p)
            elif ev(p, s, order, cache) != ex: return not ex
        while rest:                   # the parts that are linked by variables of the block
            comp = [rest.pop()]; mine = fvs(comp[0]) & set(vs); grown = True
            while grown:
                grown = False
                for p in rest[:]:
                    if not fvs(p).isdisjoint(mine):
                        comp.append(p); rest.remove(p); mine = mine | (fvs(p) & set(vs)); grown = True
            z = min(mine); others = [v for v in mine if v != z]
            values = (block(ex, others, comp, {**s, z: b}, order, cache) for b in order)
            if ex and not any(values): return False
            if not ex and all(values): return True
        return ex
    def run(A, alpha=None):
        A = tuple(sorted(A))
        if A not in caches: caches.clear(); caches[A] = {}       # one set of atoms at a time
        return ev(f, dict(alpha or {}), A, caches[A])
    return run

def value(f, A, alpha=None):
    """Truth of the simple type f in the abstract model (alpha, A)."""
    return evaluator(f)(A, alpha)

def value_slow(f, A, alpha=None):
    """The same with the evaluator of two_sided.py, for the comparison in check 1."""
    order = sorted(A); pos = {b: i for i, b in enumerate(order)}
    return holds(f, (order, {}, {}), {v: pos[b] for v, b in (alpha or {}).items()})

def admissible(A):
    for types in SCHEMA.values():
        inh = [any((t >> b) & 1 for b in A) for t in types]
        if any(inh) and not all(inh): return False
    return True

def all_sets():
    return [A for k in range(1, ttc.W.m + 1) for A in itertools.combinations(range(ttc.W.m), k) if admissible(A)]

def sample_sets(rnd, n, most=5):
    res = []
    while len(res) < n:
        A = tuple(sorted(rnd.sample(range(ttc.W.m), rnd.randrange(1, most + 1))))
        if admissible(A): res.append(A)
    return res

def columns(atoms, e):
    return [[d for d in range(len(atoms)) if (t >> atoms[d]) & 1] for t in SCHEMA[e]]

def product_db(A, copies=1, keep=lambda e, t: True):
    """`copies` elements for every atom in A; every extensional consists of the tuples within
    its column types that `keep` admits.  With keep true everywhere this is the largest
    database with the inhabited atoms A."""
    atoms = [b for b in sorted(A) for _ in range(copies)]
    return atoms, {e: {t for t in itertools.product(*columns(atoms, e)) if keep(e, t)} for e in SCHEMA}, {}

# ---------- the path database ----------

def refutation(tree, beta, A):
    """None if l(tree) holds at the atom beta with the inhabited atoms A.  Otherwise a path
    [(beta_0, e_0, j_0, l_0), ..., (beta_K,)]: step k of the path is a step on e_k that is
    entered through column j_k and left through column l_k, beta_{k+1} is an inhabited atom in
    that column type, and at beta_K a literal or the type of an entered column fails."""
    for t in tree[0]:
        if not (t >> beta) & 1: return [(beta,)]
    for e, j, subs in tree[1]:
        if not (SCHEMA[e][j] >> beta) & 1: return [(beta,)]
    for e, j, subs in tree[1]:
        for l, sub in zip(others(e, j), subs):
            for b2 in sorted(A):
                if (SCHEMA[e][l] >> b2) & 1:
                    rest = refutation(sub, b2, A)
                    if rest is not None: return [(beta, e, j, l)] + rest
    return None

def path_db(path, A):
    """One spare element for every atom in A, and the elements s_0, ..., s_K of the path.  An
    extensional consists of the tuples within its column types such that, for every step k of
    the path on it, s_k in column j_k is followed by s_{k+1} in column l_k."""
    atoms = sorted(A) + [node[0] for node in path]
    s = [len(A) + k for k in range(len(path))]
    rules = [(node[1], node[2], s[k], node[3], s[k + 1]) for k, node in enumerate(path[:-1])]
    keep = lambda e, t: all(t[j] != a or t[l] == b for e2, j, a, l, b in rules if e2 == e)
    return (atoms, {e: {t for t in itertools.product(*columns(atoms, e)) if keep(e, t)} for e in SCHEMA}, {}), s[0]

# ---------- the checks ----------

def check_evaluator(rnd, props, n):
    cases = types = 0
    for _ in range(n):
        tree = random_root(rnd, props, forward=False, depth=2)
        if size(tree) > 3: continue
        f, _ = flat({'x': tree}); g = nested(tree, 'x', itertools.count(1))
        db = None
        while db is None: db = random_database(rnd, SCHEMA, max_atoms=3, max_copies=2)
        ok = sat(tree, db)
        for d in range(len(db[0])):
            assert projection_holds(f, ['x'], db, {'x': d}) == (d in ok) == holds(g, db, {'x': d})
            cases += 1
        closed = ('ex', 'x', f)                                     # the evaluator of simple types
        for ty, free in ((lower(f, {'x'}, SCHEMA), ['x']), (upper(f, SCHEMA, {'x'}), ['x']),
                         (lower(closed, set(), SCHEMA), []), (upper(closed, SCHEMA, set()), [])):
            run = evaluator(ty)
            for A in sample_sets(rnd, 3, most=4):
                for image in itertools.product(A, repeat=len(free)):
                    alpha = dict(zip(free, image))
                    assert run(A, alpha) == value_slow(ty, A, alpha); types += 1
    return cases, types

def check_rung0(rnd, props, n):
    cases = 0
    for _ in range(n):
        steps = []
        for _ in range(rnd.randrange(1, 4)):                        # atoms with one column in use
            e = rnd.choice(sorted(SCHEMA)); j = rnd.randrange(len(SCHEMA[e]))
            steps.append((e, j, tuple(((), ()) for _ in others(e, j))))
        tree = (tuple(rnd.sample(props, rnd.choice((0, 1, 2)))), tuple(steps))
        lo = ell(tree, 'x', itertools.count(1)); up = upp(tree, 'x', itertools.count(1))
        f, _ = flat({'x': tree}, rnd)
        L = lower(f, {'x'}, SCHEMA); U = upper(f, SCHEMA, {'x'})
        for _ in range(4):
            db = None
            while db is None: db = random_database(rnd, SCHEMA, max_atoms=4, max_copies=3)
            A = set(db[0]); ok = sat(tree, db)
            for b in A:
                vals = {value(t, A, {'x': b}) for t in (lo, up, L, U)}
                assert len(vals) == 1
                assert all((d in ok) == (True in vals) for d in range(len(db[0])) if db[0][d] == b)
                cases += 1
    return cases

def check_atoms(rnd, props, sets, per_ext):
    """Rung 1: one atom with a selection on every column."""
    W = ttc.W; top = W.top; counts = dict(models=0, upper_best=0, lower_best=0)
    for e in sorted(SCHEMA):
        types = SCHEMA[e]; n = len(types); zs = [f"z{i + 1}" for i in range(n)]
        for _ in range(per_ext):
            sel = [rnd.choice(props + [top, top]) for _ in range(n)]
            phi = conj_all([('ext', e, tuple(zs))] + [('lit', zs[i], sel[i]) for i in range(n) if sel[i] != top])
            good = lambda l, d, atoms: (sel[l] >> atoms[d]) & 1
            for k in range(n + 1):
                for Wc in itertools.combinations(range(n), k):
                    V = [zs[i] for i in Wc]; hid = [l for l in range(n) if l not in Wc]
                    U0 = conj_all([('lit', zs[i], types[i] & sel[i]) for i in Wc]
                                  + [exists(['w'], ('lit', 'w', types[l] & sel[l])) for l in hid])
                    every = lambda l: forall(['w'], ('lit', 'w', W.neg(types[l]) | sel[l]))
                    if k >= 2: L0 = BOT
                    elif k == 1:
                        j = Wc[0]
                        L0 = conj_all([('lit', zs[j], types[j] & sel[j])] + [every(l) for l in hid])
                    else:
                        L0 = BOT
                        for j in range(n):
                            L0 = disj(L0, conj_all([exists(['w'], ('lit', 'w', types[j] & sel[j]))]
                                                   + [every(l) for l in range(n) if l != j]))
                    L = evaluator(lower(phi, set(V), SCHEMA)); U = evaluator(upper(phi, SCHEMA, set(V)))
                    L0 = evaluator(L0); U0 = evaluator(U0)
                    for A in sets:
                        for image in itertools.product(A, repeat=k):
                            alpha = dict(zip(V, image)); counts['models'] += 1
                            lo = L0(A, alpha); up = U0(A, alpha)
                            assert L(A, alpha) == lo and U(A, alpha) == up
                            if up:                                  # the largest database
                                db = product_db(A); pos = {b: i for i, b in enumerate(sorted(A))}
                                assert projection_holds(phi, V, db, {v: pos[b] for v, b in alpha.items()})
                                counts['upper_best'] += 1
                            if lo: continue
                            if k >= 2:                              # two copies, joined nowhere
                                db = product_db(A, 2, lambda e2, t: len({d % 2 for d in t}) == 1)
                                pos = {b: 2 * i for i, b in enumerate(sorted(A))}
                                s = {v: pos[alpha[v]] + (1 if i else 0) for i, v in enumerate(V)}
                            elif k == 1:                            # the path database
                                j = Wc[0]
                                tree = ((sel[j],), ((e, j, tuple(((sel[l],), ()) for l in hid)),))
                                path = refutation(tree, image[0], A); assert path is not None
                                db, s0 = path_db(path, A); s = {V[0]: s0}
                            else:                                   # no tuple passes every selection
                                db = product_db(A, 1, lambda e2, t: e2 != e or not all(good(l, t[l], sorted(A)) for l in range(n)))
                                s = {}
                            assert satisfies_schema(db, SCHEMA) and set(db[0]) == set(A)
                            assert all(db[0][s[v]] == alpha[v] for v in V)
                            assert not projection_holds(phi, V, db, s)
                            counts['lower_best'] += 1
    return counts

def check_closed_forms(rnd, props, n, per_query):
    counts = dict(forests=0, models=0, boolean=0, boolean_models=0)
    for _ in range(n):
        roots = [f"x{i + 1}" for i in range(rnd.choice((1, 1, 2, 3)))]
        while True:
            trees = {x: random_root(rnd, props, forward=False) for x in roots}
            if sum(size(t) for t in trees.values()) <= MAX_ATOMS: break
        lo = conj_all(ell(trees[x], x, itertools.count(1)) for x in roots)
        up = conj_all(upp(trees[x], x, itertools.count(1)) for x in roots)
        f1, _ = flat(trees, rnd); count = itertools.count(1)
        f2 = conj_all(nested(trees[x], x, count) for x in roots)
        types = [(evaluator(lower(f, set(roots), SCHEMA)), evaluator(upper(f, SCHEMA, set(roots)))) for f in (f1, f2)]
        lo = evaluator(lo); up = evaluator(up); counts['forests'] += 1
        for A in sample_sets(rnd, per_query):
            for image in itertools.product(A, repeat=len(roots)):
                alpha = dict(zip(roots, image)); counts['models'] += 1
                l0 = lo(A, alpha); u0 = up(A, alpha)
                for L, U in types:
                    assert L(A, alpha) == l0 and U(A, alpha) == u0
    for _ in range(n):                                              # no visible variable
        tree = random_root(rnd, props, forward=False, least=1)
        f, hyper = flat({'x': tree}, rnd); g = ('ex', 'x', f)
        variables = sorted(hyper[1])
        lo = BOT
        for v in variables: lo = disj(lo, exists([v], ell(reroot(hyper, v), v, itertools.count(1))))
        L = evaluator(lower(g, set(), SCHEMA)); lo = evaluator(lo); counts['boolean'] += 1
        for A in sample_sets(rnd, per_query):
            assert L(A) == lo(A); counts['boolean_models'] += 1
    return counts

def check_sandwich(rnd, props, n):
    counts = dict(cases=0, lower=0, query=0, upper=0)
    for _ in range(n):
        tree = random_root(rnd, props, forward=False)
        lo = ell(tree, 'x', itertools.count(1)); up = upp(tree, 'x', itertools.count(1))
        for _ in range(6):
            db = None
            while db is None: db = random_database(rnd, SCHEMA, max_atoms=4, max_copies=3)
            assert satisfies_schema(db, SCHEMA)
            A = set(db[0]); ok = sat(tree, db)
            val = {b: (value(lo, A, {'x': b}), value(up, A, {'x': b})) for b in A}
            for d in range(len(db[0])):
                l0, u0 = val[db[0][d]]
                assert (not l0 or d in ok) and (d not in ok or u0)
                counts['cases'] += 1; counts['lower'] += l0; counts['query'] += d in ok; counts['upper'] += u0
    return counts

def check_best(rnd, props, n, per_query, forward):
    """Upper: where u(tree) holds, the query holds in the product database.  Lower: where
    l(tree) fails, the path database refutes the query; required for forward tree queries."""
    counts = dict(queries=0, models=0, upper_best=0, outside=0, refuted=0, no_database=0, holds_anyway=0, longest=0)
    for _ in range(n):
        tree = random_root(rnd, props, forward, least=1)
        if not forward and is_forward(tree): continue
        counts['queries'] += 1
        lo = evaluator(ell(tree, 'x', itertools.count(1))); up = evaluator(upp(tree, 'x', itertools.count(1)))
        T, rest = nodes(tree)
        for A in sample_sets(rnd, per_query):
            big = product_db(A); ok = sat(tree, big); pos = {b: i for i, b in enumerate(sorted(A))}
            inhabited = sum(1 << b for b in A)
            for b in A:
                counts['models'] += 1
                assert up(A, {'x': b}) == (pos[b] in ok)            # may = models of the upper type
                counts['upper_best'] += pos[b] in ok
                path = refutation(tree, b, A)
                assert (path is None) == lo(A, {'x': b})
                at_root = bool((T >> b) & 1)                        # the flattened closed forms
                assert lo(A, {'x': b}) == (at_root and not any(u & inhabited & ~Tw for u, Tw in rest))
                assert up(A, {'x': b}) == (at_root and all(u & inhabited & Tw for u, Tw in rest))
                if path is None: continue
                counts['outside'] += 1; counts['longest'] = max(counts['longest'], len(path) - 1)
                db, s0 = path_db(path, A)
                assert set(db[0]) == set(A) and db[0][s0] == b
                if not satisfies_schema(db, SCHEMA): counts['no_database'] += 1
                elif s0 in sat(tree, db): counts['holds_anyway'] += 1
                else: counts['refuted'] += 1
        if forward: assert counts['refuted'] == counts['outside']
    return counts

def check_two_visible(rnd, props, n, per_query):
    counts = dict(queries=0, models=0, databases=0)
    for _ in range(n):
        tree = random_root(rnd, props, forward=False, depth=2, least=1)
        if size(tree) > 3: continue
        f, hyper = flat({'x': tree})
        hidden = sorted(v for v in hyper[1] if v != 'x')
        v = rnd.choice(hidden)
        g = f                                                       # v becomes visible: drop its quantifier
        def drop(h):
            if h[0] != 'ex': return h
            return drop(h[2]) if h[1] == v else ('ex', h[1], drop(h[2]))
        g = drop(f); V = ['x', v]
        L = lower(g, set(V), SCHEMA); counts['queries'] += 1
        for A in sample_sets(rnd, per_query):
            for image in itertools.product(A, repeat=2):
                assert not value(L, A, dict(zip(V, image))); counts['models'] += 1
        db = None
        while db is None: db = random_database(rnd, SCHEMA, max_atoms=2, max_copies=2)
        n0 = len(db[0])
        two = (db[0] + db[0], {e: {t for t in r} | {tuple(d + n0 for d in t) for t in r} for e, r in db[1].items()}, {})
        assert satisfies_schema(two, SCHEMA)
        for d in range(n0):
            for d2 in range(n0):
                assert not projection_holds(g, V, two, {'x': d, v: d2 + n0}); counts['databases'] += 1
    return counts

def search(tree, A, rnd, tries):
    """A random database with the inhabited atoms A in which the tree query holds nowhere."""
    for _ in range(tries):
        db = random_database(rnd, SCHEMA, max_copies=3, inhabited=sorted(A))
        if not sat(tree, db): return db
    return None

def check_examples(rnd, nm):
    """The examples of the document, for the first schema, on all admissible sets of atoms."""
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); sets = all_sets()
    assert SCHEMA['e'] == (a, b) and SCHEMA['f'] == (c, a)
    print(" 10. examples; e has the column types (a, b) and f has (c, a)")

    # a selection, and two joins along foreign keys
    for name, f in (('selection', ('ex', 'y', conj(('ext', 'e', ('x', 'y')), ('lit', 'y', c)))),
                    ('chain', exists(['y', 'z'], conj_all([('ext', 'e', ('x', 'y')), ('ext', 'f', ('y', 'z')), ('lit', 'z', b)])))):
        print(f"     {name}   ", show(f, nm))
        print("       L =", show(lower(f, {'x'}, SCHEMA), nm), "    U =", show(upper(f, SCHEMA, {'x'}), nm))

    # chains of k atoms, e and f in turn, with a literal at the end: forward, with long paths
    for k in (2, 4, 6, 8):
        tree = ((W.neg(c),), ())
        for i in reversed(range(k)): tree = ((), (('ef'[i % 2], 0, (tree,)),))
        assert is_forward(tree) and size(tree) == k
        lo = evaluator(ell(tree, 'x', itertools.count(1))); outside = longest = 0
        for A in sets:
            for beta in A:
                path = refutation(tree, beta, A)
                assert (path is None) == lo(A, {'x': beta})
                if path is None: continue
                db, s0 = path_db(path, A)
                assert satisfies_schema(db, SCHEMA) and set(db[0]) == set(A) and db[0][s0] == beta and s0 not in sat(tree, db)
                outside += 1; longest = max(longest, len(path) - 1)
        print(f"     chain of {k} atoms: the path database refutes all {outside} abstract models outside l(tree); longest path {longest}")

    # a quantifier between an atom and the conjunction that shares its variable
    forms = [('nested', ('ex', 'y', conj_all([('ext', 'e', ('x', 'y')), ('lit', 'y', W.neg(a)), ('ex', 'v', ('ext', 'f', ('y', 'v')))]))),
             ('flat', exists(['y', 'v'], conj_all([('ext', 'e', ('x', 'y')), ('ext', 'f', ('y', 'v')), ('lit', 'y', W.neg(a))]))),
             ('between', ('ex', 'y', conj(('ex', 'v', conj(('ext', 'e', ('x', 'y')), ('ext', 'f', ('y', 'v')))), ('lit', 'y', W.neg(a)))))]
    types = [lower(f, {'x'}, SCHEMA) for _, f in forms]; runs = [evaluator(t) for t in types]
    holds_in = [sum(run(A, {'x': beta}) for A in sets for beta in A) for run in runs]
    for (name, f), t, n in zip(forms, types, holds_in):
        print(f"     {name:8s}", show(f, nm)); print(f"       L = {show(t, nm)}; it holds in {n} abstract models")
    assert holds_in[0] == holds_in[1] > 0 == holds_in[2] and types[2] == BOT
    assert all(runs[0](A, {'x': beta}) == runs[1](A, {'x': beta}) for A in sets for beta in A)

    # the backward step
    tree = ((), (('e', 0, (((), (('e', 1, (((c,), ()),)),)),)),))
    assert not is_forward(tree)
    f, _ = flat({'x': tree}); L0 = lower(f, {'x'}, SCHEMA)
    L = evaluator(L0); lo = evaluator(ell(tree, 'x', itertools.count(1))); best = evaluator(('lit', 'x', a & c))
    print("     backward step   ", show(f, nm)); print("       L =", show(L0, nm))
    models = gap = outside = failing = broken = 0
    for A in sets:
        for beta in A:
            models += 1
            v = L(A, {'x': beta}); assert v == lo(A, {'x': beta})
            w = best(A, {'x': beta}); assert w or not v
            gap += w and not v
            if not v:                           # the path database of a refutation of l(tree)
                failing += 1
                db, s0 = path_db(refutation(tree, beta, A), A)
                broken += (not satisfies_schema(db, SCHEMA)) or s0 in sat(tree, db)
            if w: continue
            outside += 1
            if not (a >> beta) & 1: db = product_db(A); s = sorted(A).index(beta)
            else:                               # s has one successor t, and t has one predecessor s
                b1 = min(x for x in A if (b >> x) & 1)
                atoms = sorted(A) + [beta, b1]; s, t = len(A), len(A) + 1
                db = (atoms, {e: set(itertools.product(*columns(atoms, e))) for e in SCHEMA}, {})
                db[1]['e'] = {p for p in db[1]['e'] if (p[0] == s) == (p[1] == t)}
            assert satisfies_schema(db, SCHEMA) and set(db[0]) == set(A) and db[0][s] == beta and s not in sat(tree, db)
    for _ in range(300):                        # a(x) & c(x) is a lower type
        db = None
        while db is None: db = random_database(rnd, SCHEMA, max_atoms=4, max_copies=3)
        ok = sat(tree, db)
        assert all(d in ok for d in range(len(db[0])) if ((a & c) >> db[0][d]) & 1)
    print(f"       {models} abstract models; L = l(tree) in all of them; a(x) & c(x) is a lower type in 300 random databases,")
    print(f"       and each of the {outside} abstract models outside it is refuted by a database: it is the best lower type;")
    print(f"       it holds and L fails in {gap} abstract models; the path database refutes the query in {failing - broken} of the {failing} models outside L")
    assert gap > 0 and broken > 0

    # two siblings, no visible variable
    f = exists(['x', 'y', 'v'], conj_all([('ext', 'e', ('x', 'y')), ('ext', 'e', ('x', 'v')), ('lit', 'y', c), ('lit', 'v', a)]))
    folded = exists(['x', 'y'], conj_all([('ext', 'e', ('x', 'y')), ('lit', 'y', c), ('lit', 'y', a)]))
    L0 = lower(f, set(), SCHEMA); L = evaluator(L0); L2 = evaluator(lower(folded, set(), SCHEMA))
    tree = ((), (('e', 0, (((c,), ()),)), ('e', 0, (((a,), ()),))))
    print("     siblings   ", show(f, nm)); print("       L =", show(L0, nm))
    gap = tried = 0
    for A in sets:
        if L2(A) and not L(A):
            gap += 1
            for _ in range(40):
                assert search(tree, A, rnd, 1) is None; tried += 1
    print(f"       for {gap} of the {len(sets)} sets of atoms the lower type of the folded query  {show(folded, nm)}  holds and L fails;")
    print(f"       the query holds in all {tried} random databases with these sets of atoms")
    assert gap > 0

    # a cycle
    f = ('ex', 'y', conj(('ext', 'e', ('x', 'y')), ('ext', 'f', ('y', 'x'))))
    L0 = lower(f, {'x'}, SCHEMA); L = evaluator(L0); n = 0
    for A in sets:
        db = product_db(A, 2, lambda e, t: e == 'g' or (t[0] % 2 == t[1] % 2) == (e == 'e'))
        assert satisfies_schema(db, SCHEMA)
        for d in range(len(db[0])):
            assert not L(A, {'x': db[0][d]}) and not projection_holds(f, ['x'], db, {'x': d}); n += 1
    print(f"     cycle   {show(f, nm)}:   L = {show(L0, nm)}; the query fails at all {n} elements of the two-copy databases")

def check_boolean_search(rnd, props, n, per_query, tries, more):
    """Queries without a visible variable that are forward from every root: for every sampled
    set of atoms outside the lower type, a search for a database in which the query fails,
    first with `tries` random databases and then with `more`."""
    counts = dict(queries=0, outside=0, first=0, second=0, open=0)
    for _ in range(n):
        tree = random_root(rnd, props, forward=True, depth=2, least=2)
        f, hyper = flat({'x': tree})
        if not two_way_forward(hyper) or size(tree) > 3: continue
        counts['queries'] += 1
        L = evaluator(lower(('ex', 'x', f), set(), SCHEMA))
        for A in sample_sets(rnd, per_query, most=4):
            if L(A): continue
            counts['outside'] += 1
            if search(tree, A, rnd, tries) is not None: counts['first'] += 1
            elif search(tree, A, rnd, more) is not None: counts['second'] += 1
            else: counts['open'] += 1
    return counts

def main():
    global SCHEMA
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    schemas = [("e(a,b), f(c,a), g(b,c,a)", {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}),
               ("e(a,b), f(b,a), g(c,c,c)", {'e': (a, b), 'f': (b, a), 'g': (c, c, c)})]
    for idx, (name, S) in enumerate(schemas):
        SCHEMA = S; rnd = random.Random(2026 + idx); sets = all_sets()
        print(f"schema {name}: {len(sets)} admissible sets of atoms, {sum(len(A) for A in sets)} abstract models over one variable")
        r = check_evaluator(rnd, props, 150)
        print(f"  1. evaluators: tree queries at {r[0]} elements, simple types in {r[1]} abstract models, no difference")
        print(f"  2. rung 0: 150 programs, {check_rung0(rnd, props, 150)} pairs of a database and an atom; program, closed forms and calculus agree")
        r = check_atoms(rnd, props, sets, 6)
        print(f"  3. rung 1: {6 * len(S)} atoms with selections, {r['models']} abstract models, calculus = closed forms; upper type best in all "
              f"{r['upper_best']} models of it, lower type best in all {r['lower_best']} models outside it")
        r = check_closed_forms(rnd, props, 600, 8)
        print(f"  4. closed forms: {r['forests']} forests, flat and nested, {r['models']} abstract models, no difference; "
              f"{r['boolean']} queries without a visible variable, {r['boolean_models']} sets of atoms, no difference")
        r = check_sandwich(rnd, props, 400)
        print(f"  5. soundness: 400 tree queries, {r['cases']} elements; l(tree) holds at {r['lower']}, the query at {r['query']}, u(tree) at {r['upper']}; no violation")
        r = check_best(rnd, props, 1000, 10, forward=True)
        print(f"  6. upper type best: {r['queries']} forward tree queries, {r['models']} abstract models, u(tree) holds in {r['upper_best']}, "
              f"and exactly there the query holds in the product database")
        print(f"  7. lower type best: {r['outside']} of these abstract models are outside l(tree); "
              f"all refuted by the path database (longest path {r['longest']})")
        r = check_best(rnd, props, 2000, 10, forward=False)
        print(f"     {r['queries']} tree queries that are not forward: {r['outside']} abstract models outside l(tree); refuted {r['refuted']}, "
              f"path database not a database {r['no_database']}, query holds anyway {r['holds_anyway']}")
        r = check_two_visible(rnd, props, 300, 6)
        print(f"  8. two visible variables in a component: {r['queries']} queries, lower type false in all {r['models']} abstract models; "
              f"query false at all {r['databases']} pairs of elements in different copies")
        r = check_boolean_search(rnd, props, 600, 6, 400, 20000)
        print(f"  9. no visible variable, forward from every root: {r['queries']} queries, {r['outside']} sets of atoms outside L; "
              f"refuting database found within 400 tries for {r['first']}, within 20000 more for {r['second']}, not found for {r['open']}")
        if idx == 0: check_examples(rnd, nm)
    print("all assertions passed")

if __name__ == '__main__':
    main()

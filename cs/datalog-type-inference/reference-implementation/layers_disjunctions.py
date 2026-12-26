"""Checks for the layered account "Upper and lower types for Datalog, in layers", Section 5.1:
disjunctions of forests of forward tree queries, their frame and their joined form.

A disjunct is a forest: a dict from the visible variables to tree queries, in the
representation of layers_rungs_0_to_2.py.  The frame of a disjunction has the visible
variables as roots and, below a node, one node for every step (e, j) that some disjunct has
at that node and every other column l of e.  Steps of different disjuncts through the same
column of the same extensional at the same node lead to the same nodes.

A labelling gives every node of the frame an inhabited atom, the roots their atoms in the
abstract model; it is admissible if a node that hangs in column l of a step (e, j) has an atom
in the type of column l whenever its parent has an atom in the type of column j.  The frame
type says that under every admissible labelling some disjunct is true, with every atom
e(z_1, ..., z_n) read as the conjunction of its column types.

The joined form is a program that implies the disjunction and agrees with it in thin
databases, and in all databases if no disjunct has two steps at one node that enter the same
extensional through the same column.  For every set S of steps
at the roots that is a union of the sets of such steps of some disjuncts, it has the disjunct
'the atoms of S, with one tuple for every step, and the joined form of what is left of the
disjuncts that have no other steps at the roots'.

The script checks, for the first schema of layers_rungs_0_to_2.py:

 1. the frame type is a lower type: where it holds at the atoms of the values of the visible
    variables in a random database, some disjunct holds there;
 2. it is best: for every abstract model outside it that was tried, the frame database, which
    has a spare element for every inhabited atom and an element for every node of the frame
    that a falsifying labelling reaches, is a database with that abstract model in which
    every disjunct fails at the roots;
 3. the frame type as a formula, 'for all labels (admissible -> some disjunct)', has the value
    computed from the labellings, for small frames;
 4. the lower type of the calculus for the disjunction implies the frame type, and the cases
    in which it is weaker are counted; the joined form implies the disjunction in random
    databases and is equivalent to it if no node of a disjunct has two steps that enter the
    same extensional through the same column; the lower type of the calculus for the joined
    form is the frame type, in every abstract model tried;
 5. Example 6 and the example in which merging two disjuncts at a time is not enough, on all
    admissible sets of atoms.

 6. conjunctive queries that are no forests of forward tree queries: for a disjunction of two
    conjunctive queries with the visible variable x in every component, the frame type of the
    foldings that are tree queries, without the disjuncts whose folding is degenerate or has a
    cycle, implies the disjunction in random databases, and for every abstract model outside
    it that was tried the disjunction fails at the root of a thin database that follows a
    falsifying labelling;

With the schema e(a, a) and the type symbols a and c:

 7. the reduction from tautologies: for a random formula in disjunctive normal form over k
    variables, the disjunction of chain queries that has a chain of k steps for every term,
    with c or not c at step i for the literals of the term, has a frame type that holds at an
    element of a, with atoms inside and outside c inhabited, iff the formula is a tautology.

Every statement is an assertion; the counts are printed.
"""
import itertools, random
import ttc
from ttc import World
from pretty import namer
from two_sided import lower, holds, random_database, satisfies_schema, conj_all, disj, exists, forall, show, BOT, TOP
import layers_rungs_0_to_2 as R
import layers_folding as F

# ---------- the frame ----------

def frame(disjuncts):
    """The nodes of the frame below the roots: a dict from the path of a node, which is
    (root, (e, j, l), (e', j', l'), ...), to the type of the column in which it hangs."""
    nodes = {}
    def walk(tree, path):
        for e, j, subs in tree[1]:
            for l, sub in zip(R.others(e, j), subs):
                p = path + ((e, j, l),); nodes[p] = R.SCHEMA[e][l]; walk(sub, p)
    for d in disjuncts:
        for v, tree in d.items(): walk(tree, (v,))
    return dict(sorted(nodes.items(), key=lambda kv: (len(kv[0]), kv[0])))

def true_under(tree, path, label):
    """The tree query at the node `path` with every atom read as its column types."""
    b = label.get(path)
    if b is None or not all((t >> b) & 1 for t in tree[0]): return False
    return all((R.SCHEMA[e][j] >> b) & 1 and all(true_under(sub, path + ((e, j, l),), label)
               for l, sub in zip(R.others(e, j), subs)) for e, j, subs in tree[1])

def labellings(nodes, A, alpha):
    """The admissible labellings.  A node whose parent has no tuple for its step gets no
    label: there every disjunct that uses the node is false, whatever its atom is."""
    order = list(nodes)
    def rec(i, label):
        if i == len(order):
            yield label; return
        p = order[i]; e, j, l = p[-1]; parent = label.get(p[:-1])
        if parent is None or not (R.SCHEMA[e][j] >> parent) & 1:
            yield from rec(i + 1, label); return
        for b in A:
            if (nodes[p] >> b) & 1: yield from rec(i + 1, {**label, p: b})
    yield from rec(0, {(v,): b for v, b in alpha.items()})

def falsifier(disjuncts, nodes, A, alpha):
    """An admissible labelling under which every disjunct is false, or None: the frame type
    holds in (alpha, A) iff there is none."""
    for label in labellings(nodes, A, alpha):
        if not any(all(true_under(t, (v,), label) for v, t in d.items()) for d in disjuncts): return label
    return None

def frame_formula(disjuncts, nodes):
    """for all labels. (admissible -> some disjunct, with atoms as column types)"""
    name = {p: f"n{i}" for i, p in enumerate(nodes)}
    for d in disjuncts:
        for v in d: name[(v,)] = v
    def ceil(tree, path):
        cs = [('lit', name[path], t) for t in tree[0]]
        for e, j, subs in tree[1]:
            cs.append(('lit', name[path], R.SCHEMA[e][j]))
            cs.extend(ceil(sub, path + ((e, j, l),)) for l, sub in zip(R.others(e, j), subs))
        return conj_all(cs)
    body = BOT
    for d in disjuncts: body = disj(body, conj_all([ceil(t, (v,)) for v, t in sorted(d.items())]))
    for p in nodes:
        e, j, l = p[-1]                    # not admissible: the parent is in column j and the node not in column l
        body = disj(body, ('and', ('lit', name[p[:-1]], R.SCHEMA[e][j]), ('lit', name[p], ttc.W.neg(nodes[p]))))
    return forall([name[p] for p in nodes], body)

def frame_db(nodes, label, A, roots):
    """The frame database of a labelling: spares, the roots and the labelled nodes; a tuple
    with a node in the column of one of its steps has the nodes of that step in the others."""
    atoms = sorted(A); el = {}
    for p in [(v,) for v in roots] + list(nodes):
        if p in label: el[p] = len(atoms); atoms.append(label[p])
    rules = [(p[-1][0], p[-1][1], el[p[:-1]], p[-1][2], el[p]) for p in nodes if p in el]
    keep = lambda e, t: all(t[j] != a or t[l] == b for e2, j, a, l, b in rules if e2 == e)
    return (atoms, {e: {t for t in itertools.product(*R.columns(atoms, e)) if keep(e, t)} for e in R.SCHEMA}, {}), el

# ---------- programs ----------

def program(disjuncts):
    count = itertools.count(1); f = BOT
    for d in disjuncts: f = disj(f, conj_all([R.nested(t, v, count) for v, t in sorted(d.items())]))
    return f

def joined(disjuncts, count):
    """The joined form of a disjunction of forests."""
    ports = [frozenset((v, e, j) for v, t in d.items() for e, j, _ in t[1]) for d in disjuncts]
    if not any(ports):
        f = BOT
        for d in disjuncts: f = disj(f, conj_all([('lit', v, t) for v, tree in sorted(d.items()) for t in tree[0]]))
        return f
    unions = set(ports)
    while True:
        more = {s | t for s in unions for t in unions} - unions
        if not more: break
        unions |= more
    f = BOT
    for S in sorted(unions, key=sorted):
        child = {}; atoms = []; ys = []
        for v, e, j in sorted(S):
            args = []
            for i in range(len(R.SCHEMA[e])):
                if i == j: args.append(v); continue
                y = f"y{next(count)}"; ys.append(y); args.append(y); child[(v, e, j, i)] = y
            atoms.append(('ext', e, tuple(args)))
        rest = []
        for d, P in zip(disjuncts, ports):
            if not P <= S: continue
            new = {}
            def add(y, tree):
                old = new.get(y, ((), ())); new[y] = (old[0] + tree[0], old[1] + tree[1])
            for v, tree in d.items():
                add(v, (tree[0], ()))
                for e, j, subs in tree[1]:
                    for l, sub in zip(R.others(e, j), subs): add(child[(v, e, j, l)], sub)
            rest.append(new)
        f = disj(f, exists(ys, conj_all(atoms + [joined(rest, count)])))
    return f

# ---------- the checks ----------

def separated(tree):
    """No two steps at one node enter the same extensional through the same column."""
    ports = [(e, j) for e, j, _ in tree[1]]
    return len(ports) == len(set(ports)) and all(separated(sub) for _, _, subs in tree[1] for sub in subs)

def flipped(rnd, tree):
    """The tree with one of its literals negated, or None if it has none."""
    places = []
    def walk(t, path):
        places.extend((path, i) for i in range(len(t[0])))
        for k, (e, j, subs) in enumerate(t[1]):
            for m, sub in enumerate(subs): walk(sub, path + ((k, m),))
    walk(tree, ())
    if not places: return None
    path, i = rnd.choice(places)
    def change(t, path):
        if not path: return t[0][:i] + (ttc.W.neg(t[0][i]),) + t[0][i + 1:], t[1]
        (k, m), rest = path[0], path[1:]; e, j, subs = t[1][k]
        return t[0], t[1][:k] + ((e, j, subs[:m] + (change(subs[m], rest),) + subs[m + 1:]),) + t[1][k + 1:]
    return change(tree, path)

def random_disjunction(rnd, props, roots):
    """Two or three random forests; half of the time one of them is another one with a literal
    negated, so that the disjuncts can be played off against each other."""
    while True:
        ds = []
        for _ in range(rnd.choice((2, 2, 3))):
            d = {v: R.random_root(rnd, props, forward=True, depth=2) for v in roots if len(roots) == 1 or rnd.random() < 0.8}
            if d: ds.append(d)
        if ds and rnd.random() < 0.5:
            d = dict(rnd.choice(ds)); v = rnd.choice(sorted(d)); t = flipped(rnd, d[v])
            if t is not None: d[v] = t; ds.append(d)
        if len(ds) >= 2 and all(sum(R.size(t) for t in d.values()) <= 3 for d in ds) and len(frame(ds)) <= 7: return ds

def check_frames(rnd, props, n, roots, per_query):
    c = dict(queries=0, shared=0, models=0, hold=0, outside=0, weaker=0, formulas=0, elements=0, separated=0)
    while c['queries'] < n:
        ds = random_disjunction(rnd, props, roots); nodes = frame(ds); c['queries'] += 1
        sep = all(separated(t) for d in ds for t in d.values()); c['separated'] += sep
        used = [p for d in ds for p in frame([d])]; c['shared'] += len(used) > len(set(used))
        f = program(ds); g = joined(ds, itertools.count(1))
        Lf = R.evaluator(lower(f, set(roots), R.SCHEMA)); Lg = R.evaluator(lower(g, set(roots), R.SCHEMA))
        F = R.evaluator(frame_formula(ds, nodes)) if len(nodes) <= 4 else None
        for A in R.sample_sets(rnd, per_query, most=4):
            for image in itertools.product(A, repeat=len(roots)):
                alpha = dict(zip(roots, image)); c['models'] += 1
                label = falsifier(ds, nodes, A, alpha); value = label is None; c['hold'] += value
                if F is not None and len(A) <= 3:
                    assert F(A, alpha) == value; c['formulas'] += 1          # 3
                plain = Lf(A, alpha)
                assert not plain or value; c['weaker'] += value and not plain  # 4
                assert Lg(A, alpha) == value
                if value: continue
                c['outside'] += 1                                              # 2
                db, el = frame_db(nodes, label, A, roots)
                assert satisfies_schema(db, R.SCHEMA) and set(db[0]) == set(A)
                assert all(db[0][el[(v,)]] == alpha[v] for v in roots)
                assert not any(all(el[(v,)] in R.sat(t, db) for v, t in d.items()) for d in ds)
            db = None                                                          # 1
            while db is None: db = random_database(rnd, R.SCHEMA, max_copies=2, inhabited=list(A))
            D = range(len(db[0])); sats = [{v: R.sat(t, db) for v, t in d.items()} for d in ds]
            for image in itertools.product(D, repeat=len(roots)):
                s = dict(zip(roots, image)); c['elements'] += 1
                truth = any(all(s[v] in ok for v, ok in sd.items()) for sd in sats)
                if falsifier(ds, nodes, A, {v: db[0][d] for v, d in s.items()}) is None: assert truth
                assert holds(f, db, s) == truth and (holds(g, db, s) == truth if sep else not holds(g, db, s) or truth)
    return c

def check_examples(nm):
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); sets = R.all_sets()
    def count(pred): return sum(1 for A in sets for beta in A if pred(A, beta))
    def frame_type(ds):
        nodes = frame(ds); return lambda A, beta: falsifier(ds, nodes, A, {'x': beta}) is None
    is_a = lambda A, beta: bool((a >> beta) & 1)
    # Example 6: e(x,y), c(y)  or  e(x,v), not c(v)
    ds = [{'x': ((), (('e', 0, (((c,), ()),)),))}, {'x': ((), (('e', 0, (((W.neg(c),), ()),)),))}]
    ft = frame_type(ds); Lg = R.evaluator(lower(joined(ds, itertools.count(1)), {'x'}, R.SCHEMA))
    assert all(ft(A, beta) == is_a(A, beta) == Lg(A, {'x': beta}) for A in sets for beta in A)
    print(f"  5. Example 6: the frame type and the lower type of the joined form are a(x), in all {count(lambda A, beta: True)} abstract models; "
          f"joined form: {show(joined(ds, itertools.count(1)), nm)}")
    # merging two disjuncts is not enough
    t1 = ((), (('e', 0, (((c,), ()),)), ('f', 1, (((b,), ()),))))
    t2 = ((), (('e', 0, (((W.neg(c),), ()),)),)); t3 = ((), (('f', 1, (((W.neg(b),), ()),)),))
    ds = [{'x': t1}, {'x': t2}, {'x': t3}]; ft = frame_type(ds)
    assert all(ft(A, beta) == is_a(A, beta) for A in sets for beta in A)
    E = lambda y: ('ext', 'e', ('x', y)); F = lambda z: ('ext', 'f', (z, 'x')); lit = lambda v, t: ('lit', v, t)
    merged_e = ('or', ('ex', 'y', ('and', E('y'), ('or', ('and', lit('y', c), ('ex', 'z', ('and', F('z'), lit('z', b)))), lit('y', W.neg(c))))),
                ('ex', 'z2', ('and', F('z2'), lit('z2', W.neg(b)))))
    merged_f = ('or', ('ex', 'z', ('and', F('z'), ('or', ('and', lit('z', b), ('ex', 'y', ('and', E('y'), lit('y', c)))), lit('z', W.neg(b))))),
                ('ex', 'y2', ('and', E('y2'), lit('y2', W.neg(c)))))
    plain = R.evaluator(lower(program(ds), {'x'}, R.SCHEMA))
    Le = R.evaluator(lower(merged_e, {'x'}, R.SCHEMA)); Lf = R.evaluator(lower(merged_f, {'x'}, R.SCHEMA))
    Lg = R.evaluator(lower(joined(ds, itertools.count(1)), {'x'}, R.SCHEMA))
    rnd = random.Random(5); dbs = 0
    while dbs < 300:
        db = random_database(rnd, R.SCHEMA)
        if db is None: continue
        dbs += 1
        for d in range(len(db[0])):
            v = holds(program(ds), db, {'x': d})
            assert v == holds(merged_e, db, {'x': d}) == holds(merged_f, db, {'x': d}) == ((a >> db[0][d]) & 1 == 1)
    assert all(Lg(A, {'x': beta}) == is_a(A, beta) for A in sets for beta in A)
    for L in (plain, Le, Lf): assert all(not L(A, {'x': beta}) or is_a(A, beta) for A in sets for beta in A)
    lost = [count(lambda A, beta, L=L: is_a(A, beta) and not L(A, {'x': beta})) for L in (plain, Le, Lf)]
    print(f"     three disjuncts with two steps at the root: the program is equivalent to a(x) in {dbs} random databases; a(x) holds in "
          f"{count(is_a)} abstract models; the lower type of the calculus fails in {lost[0]} of them for the disjunction as written, in {lost[1]} "
          f"after merging the steps on e and in {lost[2]} after merging the steps on f, and in none for the joined form")

def thin_frame_db(A, beta, label, root, depth, rnd):
    """A database as `layers_folding.thin_db` builds it, with one root of the atom beta: within
    `depth` tuples of the root every element stands in exactly one tuple for every column type
    that it has, with new elements in the other columns, and beyond that the tuples are
    completed with spares.  An element at a node of the frame gets the atom of the labelling,
    every other new element a random one."""
    S = R.SCHEMA; order = sorted(A); kinds = list(order) + [beta]; spare = {b: i for i, b in enumerate(order)}
    col = lambda e, l: [b for b in order if (S[e][l] >> b) & 1]
    rels = {e: set(itertools.product(*[[spare[b] for b in col(e, l)] for l in range(len(S[e]))])) for e in S}
    queue = [(len(order), None, 0, (root,))]
    while queue:
        c, made, d, path = queue.pop()
        for e in sorted(S):
            for i, t in enumerate(S[e]):
                if not (t >> kinds[c]) & 1 or made == (e, i): continue
                tup = [None] * len(S[e]); tup[i] = c
                for l in range(len(S[e])):
                    if l == i: continue
                    if d == depth: tup[l] = spare[rnd.choice(col(e, l))]; continue
                    p = path + ((e, i, l),) if path is not None else None
                    if p not in label: p = None
                    kinds.append(label[p] if p is not None else rnd.choice(col(e, l)))
                    tup[l] = len(kinds) - 1; queue.append((tup[l], (e, l), d + 1, p))
                rels[e].add(tuple(tup))
    return (kinds, rels, {}), len(order)

def check_folded(rnd, props, n, per_query):
    c = dict(queries=0, dropped=0, changed=0, models=0, hold=0, gain=0, outside=0, elements=0, sound=0, largest=0)
    while c['queries'] < n:
        q1 = F.random_query(rnd, props, ['x'], most=3)
        if rnd.random() < 0.5 and q1[1]:                       # the same query with other names and a literal negated
            name = lambda y: y if y == 'x' else y + 'b'
            v = rnd.choice(sorted(q1[1])); lits = {name(y): list(ts) for y, ts in q1[1].items()}
            lits[name(v)] = [ttc.W.neg(lits[name(v)][0])] + lits[name(v)][1:]
            q2 = ([(e, tuple(name(y) for y in args)) for e, args in q1[0]], lits, ['x'])
        else:
            q2 = F.random_query(rnd, props, ['x'], most=3)
        folded = [F.fold(q)[0] for q in (q1, q2)]
        kept = [qf for qf in folded if qf is not None and F.shape(qf) == 'tree']
        if not kept and rnd.random() < 0.9: continue           # mostly disjunctions of which a disjunct is left
        c['queries'] += 1; c['dropped'] += 2 - len(kept); ds = [F.trees(qf) for qf in kept]
        c['changed'] += sum(1 for q, qf in zip((q1, q2), folded) if qf in kept and not F.same_query(qf, q))
        nodes = frame(ds); los = [R.evaluator(R.ell(d['x'], 'x', itertools.count(1))) for d in ds]
        depth = max(len(q[0]) for q in (q1, q2))
        for A in R.sample_sets(rnd, per_query, most=3):
            for beta in A:
                c['models'] += 1; label = falsifier(ds, nodes, A, {'x': beta})
                if label is None:
                    c['hold'] += 1; c['gain'] += not any(lo(A, {'x': beta}) for lo in los); continue
                c['outside'] += 1
                db, root = thin_frame_db(A, beta, label, 'x', depth, rnd); c['largest'] = max(c['largest'], len(db[0]))
                assert satisfies_schema(db, R.SCHEMA) and set(db[0]) == set(A) and db[0][root] == beta
                assert not F.matches(q1, db, {'x': root}) and not F.matches(q2, db, {'x': root})
            db = F.random_db(rnd, A)
            for d in range(len(db[0])):
                c['elements'] += 1
                if falsifier(ds, nodes, tuple(sorted(set(db[0]))), {'x': db[0][d]}) is None:
                    c['sound'] += 1; assert F.matches(q1, db, {'x': d}) or F.matches(q2, db, {'x': d})
    return c

def check_tautologies(rnd, n):
    W = ttc.W; a, c = W.sym['a'], W.sym['c']; R.SCHEMA = {'e': (a, a)}
    inside = [i for i in range(W.m) if (a >> i) & 1 and (c >> i) & 1][0]
    outside = [i for i in range(W.m) if (a >> i) & 1 and not (c >> i) & 1][0]
    res = dict(formulas=0, tautologies=0, joined=0)
    while res['formulas'] < n:
        k = rnd.randrange(1, 5)
        terms = [{i: rnd.random() < 0.5 for i in range(k) if rnd.random() < 0.5} for _ in range(rnd.randrange(1, 7))]
        def chain(term, i=0):
            lits = (c if term[i - 1] else W.neg(c),) if i - 1 in term else ()
            return (lits, (('e', 0, (chain(term, i + 1),)),)) if i < k else (lits, ())
        ds = [{'x': chain(t)} for t in terms]; nodes = frame(ds); assert len(nodes) == k
        taut = all(any(all(v[i] == s for i, s in t.items()) for t in terms) for v in itertools.product([False, True], repeat=k))
        A = (min(inside, outside), max(inside, outside)); res['formulas'] += 1; res['tautologies'] += taut
        assert (falsifier(ds, nodes, A, {'x': inside}) is None) == taut
        if k <= 3 and len(terms) <= 4:
            L = R.evaluator(lower(joined(ds, itertools.count(1)), {'x'}, R.SCHEMA))
            assert L(A, {'x': inside}) == taut; res['joined'] += 1
    return res

def main():
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    R.SCHEMA = {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}; rnd = random.Random(2031)
    print(f"schema e(a,b), f(c,a), g(b,c,a): {len(R.all_sets())} admissible sets of atoms")
    for roots, n in ((['x'], 400), (['x1', 'x2'], 200)):
        r = check_frames(rnd, props, n, roots, 4)
        print(f"  1-4. disjunctions of forests of forward tree queries with {len(roots)} visible variable(s): {r['queries']} disjunctions, in "
              f"{r['shared']} of them two disjuncts share a node of the frame below the roots; {r['models']} abstract models, the frame type "
              f"holds in {r['hold']}; all {r['outside']} models outside it refuted by the frame database; the frame type as a formula agrees "
              f"in {r['formulas']} models; the lower type of the calculus for the disjunction implies it and fails in {r['weaker']} models "
              f"in which it holds; the lower type for the joined form is the frame type in all models; {r['elements']} assignments in random "
              f"databases, the frame type implies the disjunction, the joined form implies it and is equivalent to it for the "
              f"{r['separated']} disjunctions in which no node has two steps through one column of one extensional")
    check_examples(nm)
    r = check_folded(rnd, props, 300, 4)
    print(f"  6. disjunctions of two conjunctive queries: {r['queries']} disjunctions, {r['changed']} disjuncts changed by folding and {r['dropped']} "
          f"dropped; {r['models']} abstract models, the frame type of the foldings holds in {r['hold']}, in {r['gain']} of them no closed form "
          f"of a disjunct holds; in all {r['outside']} models outside it the disjunction fails at the root of a thin database (up to "
          f"{r['largest']} elements); {r['elements']} elements of random databases, the frame type holds at {r['sound']} and the disjunction too")
    ttc.W = World(['a', 'c']); rnd = random.Random(2032)
    r = check_tautologies(rnd, 400)
    print("schema e(a,a)")
    print(f"  7. {r['formulas']} formulas in disjunctive normal form over up to 4 variables, {r['tautologies']} tautologies: the frame type of the "
          f"disjunction of chain queries holds iff the formula is a tautology; the same for the lower type of the joined form, for {r['joined']} of them")

if __name__ == "__main__":
    main()

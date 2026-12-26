"""Checks for the layered account "Upper and lower types for Datalog, in layers", Sections 4.7
to 4.9 and Proposition 11: conjunctive queries that are not forward tree queries, their
folding, and thin databases.

A conjunctive query is given in flat form, by its atoms (e, args), the literals on its
variables and its visible variables.  Its folding identifies variables by the least
equivalence such that two atoms of one extensional that agree in one column agree in all
columns.  The folding is degenerate if it identifies two visible variables or gives an atom
the same variable in two columns.  A query is separated if no two of its atoms belong to one
extensional and share a variable in the same column; foldings are separated.

A database is thin if every element stands in a column of an extensional in at most one
tuple.  A grown database is built from a root for every inhabited atom: every element makes,
for every column type that it has and in which it does not stand yet, one tuple with new
elements in the other columns.  It is thin, and its elements and tuples form a forest.  The
script uses finite pieces of grown databases: `thin_db` grows around given roots to a depth
that no match of the query at hand can exceed and completes the tuples below with spare
elements, so that the result is a database; `grown` cuts off below a depth; `unravelling`
grows over a given database.

`Game` decides, for a separated tree query without a visible variable and a set A of atoms,
whether the query holds in every grown database with the inhabited atoms A.  It does not use
the closed forms: it computes the greatest set of states from which the tuples below an
element can be chosen so that no match has its topmost element there.

The script checks, for two schemas with binary extensionals and one with a ternary one:

 1. the matcher for conjunctive queries against the evaluator of two_sided.py;
 2. Lemmas 5 and 6: in the thin databases, a query holds at the roots exactly if its folding
    is not degenerate and holds there; the same in grown databases over random databases,
    whose map into the database carries the folding along;
 3. Theorem 4(a): if the folding is degenerate, or has a component with a cycle or with two
    visible variables, the query fails at the roots of a thin database, for every abstract
    model tried;
 4. Theorem 4(b) and Corollary 2: if the folding is a forest of tree queries with one visible
    variable each, the lower type of the calculus for the folding is the conjunction of the
    closed forms, it implies the query in random databases, and for every abstract model
    outside it the query fails at the roots of a thin database that follows the path of
    Theorem 2;
 5. the same for queries that are made from a folded query by copying atoms, so that their
    folding is known, and Proposition 6: for a query with a cycle the lower type of the
    calculus is false in every abstract model tried;
 6. Proposition 11: a query with two visible variables that the folding identifies fails at
    two different roots, and the query in which two visible variables are one variable is
    treated as in 3 and 4;
 7. Theorem 3: for tree queries without a visible variable, also after copying atoms, the
    closed form for the folding (some variable has a fitting atom and no open edge points
    away from it) agrees with the lower type of the calculus and with the game; where it
    holds the query holds in random databases, and where it fails the rule of the proof
    gives a grown database without a match; queries whose folding is degenerate or has a
    cycle have no match in a grown database; a search for finite databases without a match
    is counted, not required;
 8. Examples 4 and 5 and the query after Theorem 3, for the first schema, on all admissible
    sets of atoms, and the game on a disjunction in which the database chooses the disjunct;
 9. Lemma 7: for every tenth abstract model of 3 to 6 at which the query need not hold, and
    for a third of the cases of 7 with a grown database, the finite database of the lemma, with
    histories as deep as the query has atoms, is a database in which the query fails; for a
    part of these also with histories as deep as the lemma states, with the number of atoms
    as an upper bound for the depth of the rule in 7.

Every statement except the count of the search is an assertion; the counts are printed.
"""
import itertools, random
import ttc
from ttc import World
from pretty import namer
from two_sided import lower, projection_holds, random_database, satisfies_schema, conj_all, exists, show
import layers_rungs_0_to_2 as R

# ---------- conjunctive queries ----------

def variables(q):
    atoms, lits, V = q
    return sorted({x for _, args in atoms for x in args} | {x for x in lits if lits[x]} | set(V))

def formula(q):
    atoms, lits, V = q
    cs = [('lit', x, t) for x in sorted(lits) for t in lits[x]] + [('ext', e, args) for e, args in atoms]
    return exists([x for x in variables(q) if x not in V], conj_all(cs))

def components(q):
    """The connected components of the query, as lists of atom indices, and the function that
    maps a variable to the representative of its component."""
    atoms, lits, V = q
    parent = {x: x for x in variables(q)}
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    for _, args in atoms:
        for y in args[1:]: parent[find(y)] = find(args[0])
    groups = {}
    for i, (_, args) in enumerate(atoms): groups.setdefault(find(args[0]), []).append(i)
    return list(groups.values()), find

def acyclic(q):
    """Whether the variables and atoms of every component form a tree."""
    atoms = q[0]
    return all(sum(len(atoms[i][1]) for i in group) == len({x for i in group for x in atoms[i][1]}) + len(group) - 1
               for group in components(q)[0])

def shape(q):
    """'tree' if every component is a tree of atoms with exactly one visible variable.
    Otherwise the first defect found: 'cycle', 'two visible' or 'no visible'."""
    atoms, lits, V = q
    groups, find = components(q)
    used = {x for _, args in atoms for x in args}
    for x in variables(q):
        if x not in used and x not in V: return 'no visible'
    for group in groups:
        nodes = {x for i in group for x in atoms[i][1]}
        edges = sum(len(atoms[i][1]) for i in group)
        if edges != len(nodes) + len(group) - 1: return 'cycle'
        visible = len(nodes & set(V))
        if visible != 1: return 'two visible' if visible else 'no visible'
    return 'tree'

def fold(q):
    """The folding of the query, or None with the reason if it is degenerate."""
    atoms, lits, V = q
    parent = {x: x for x in variables(q)}
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    changed = True
    while changed:
        changed = False
        for (e, a1), (e2, a2) in itertools.combinations(atoms, 2):
            if e != e2 or not any(find(x) == find(y) for x, y in zip(a1, a2)): continue
            for x, y in zip(a1, a2):
                if find(x) != find(y): parent[find(y)] = find(x); changed = True
    classes = {}
    for x in variables(q): classes.setdefault(find(x), []).append(x)
    name = {}
    for members in classes.values():
        visible = [x for x in members if x in V]
        if len(visible) > 1: return None, 'visible variables identified'
        for x in members: name[x] = visible[0] if visible else min(members)
    new_atoms = []
    for e, args in atoms:
        folded = (e, tuple(name[x] for x in args))
        if len(set(folded[1])) < len(folded[1]): return None, 'repeated argument'
        if folded not in new_atoms: new_atoms.append(folded)
    new_lits = {}
    for x in lits:
        for t in lits[x]:
            if t not in new_lits.setdefault(name[x], []): new_lits[name[x]].append(t)
    return (new_atoms, new_lits, list(V)), None

def separated(q):
    return R.two_way_forward((q[0], q[1]))

def same_query(q1, q2):
    norm = lambda q: (set(q[0]), {x: frozenset(ts) for x, ts in q[1].items() if ts}, list(q[2]))
    return norm(q1) == norm(q2)

def hyper(q):
    """The query in the form that layers_rungs_0_to_2.py uses: atoms, and the literals of every variable."""
    return q[0], {x: list(q[1].get(x, [])) for x in variables(q)}

def trees(q):
    """The tree queries of a query of shape 'tree', one for every visible variable."""
    return {v: R.reroot(hyper(q), v) for v in q[2]}

def random_query(rnd, props, visible, most=4):
    """A random query with the given visible variables and at most `most` atoms, in which
    every component has a visible variable."""
    while True:
        width = max(len(types) for types in R.SCHEMA.values())
        pool = list(visible) + [f"y{i}" for i in range(1, rnd.randrange(max(2, width), max(5, width + 2)))]
        atoms = []
        for _ in range(rnd.randrange(2, most + 1)):
            e = rnd.choice(sorted(R.SCHEMA))
            atom = (e, tuple(rnd.sample(pool, len(R.SCHEMA[e]))))
            if atom not in atoms: atoms.append(atom)
        used = {x for _, args in atoms for x in args}
        if not set(visible) <= used: continue
        lits = {x: [rnd.choice(props)] for x in sorted(used) if rnd.random() < 0.3}
        q = (atoms, lits, list(visible))
        groups, _ = components(q)
        if all({x for i in group for x in atoms[i][1]} & set(visible) for group in groups): return q

def substitute(q, old, new):
    """The query in which the visible variable `old` is the visible variable `new`."""
    atoms, lits, V = q; atoms2 = []
    for e, args in atoms:
        atom = (e, tuple(new if x == old else x for x in args))
        if atom not in atoms2: atoms2.append(atom)
    lits2 = {}
    for x, ts in lits.items():
        for t in ts:
            if t not in lits2.setdefault(new if x == old else x, []): lits2[new if x == old else x].append(t)
    return atoms2, lits2, [v for v in V if v != old]

def unfold(rnd, q, steps):
    """A query whose folding is the separated query q.  A step copies an atom.  It keeps one
    argument and takes new variables, copies of the others, in the other columns, which gives
    a step back through the column that it kept; or it replaces one argument by another copy
    of the same variable, which closes a cycle.  A literal may move to a copy."""
    atoms = list(q[0]); lits = {x: list(ts) for x, ts in q[1].items()}; copy_of = {}
    count = itertools.count(1); orig = lambda y: copy_of.get(y, y)
    for _ in range(steps):
        e, args = rnd.choice(atoms)
        twins = [(l, z) for l, y in enumerate(args) for z in [orig(y)] + sorted(copy_of)
                 if orig(z) == orig(y) and z != y and z not in args]
        if twins and rnd.random() < 0.6:
            l, z = rnd.choice(twins); new = args[:l] + (z,) + args[l + 1:]
        else:
            keep = rnd.randrange(len(args)); new = []
            for l, y in enumerate(args):
                if l == keep: new.append(y); continue
                z = f"z{next(count)}"; copy_of[z] = orig(y); new.append(z)
            new = tuple(new)
        if (e, new) not in atoms: atoms.append((e, new))
    used = {x for _, args in atoms for x in args}
    for z in sorted(copy_of):
        o = copy_of[z]
        if z in used and lits.get(o) and rnd.random() < 0.5:
            t = rnd.choice(lits[o]); lits.setdefault(z, []).append(t)
            if rnd.random() < 0.5: lits[o].remove(t)
    return atoms, {x: ts for x, ts in lits.items() if ts}, list(q[2])

def split_visible(rnd, q):
    """The folded tree query q with the visible variable x, as a query with the visible
    variables x1 and x2 that its folding identifies: an atom at the root is copied with x2 in
    the place of x1, one other argument kept and new variables in the remaining columns."""
    ren = lambda y: 'x1' if y == 'x' else y
    atoms = [(e, tuple(ren(y) for y in args)) for e, args in q[0]]
    lits = {ren(y): list(ts) for y, ts in q[1].items()}
    at_root = [atom for atom in atoms if 'x1' in atom[1]]
    if not at_root: return None
    e, args = rnd.choice(at_root); keep = rnd.choice([l for l, y in enumerate(args) if y != 'x1'])
    atoms.append((e, tuple('x2' if y == 'x1' else (y if l == keep else f"z{l}") for l, y in enumerate(args))))
    return atoms, lits, ['x1', 'x2']

# ---------- matching ----------

def index(db):
    if 'index' not in db[2]:
        table = {}
        for e, tuples in db[1].items():
            for t in tuples:
                for i, d in enumerate(t): table.setdefault((e, i, d), []).append(t)
        db[2]['index'] = table
    return db[2]['index']

def matches(q, db, s):
    """Whether an assignment that extends s satisfies the query in the database."""
    atoms, lits, V = q; table = index(db); kinds = db[0]
    ok = lambda x, d: all((t >> kinds[d]) & 1 for t in lits.get(x, []))
    if not all(ok(x, d) for x, d in s.items()): return False
    def go(todo, s):
        if not todo:
            return all(any(ok(x, d) for d in range(len(kinds))) for x in lits if x not in s)
        i = next((i for i in todo if any(x in s for x in atoms[i][1])), todo[0])
        e, args = atoms[i]; rest = [j for j in todo if j != i]
        bound = [(p, s[x]) for p, x in enumerate(args) if x in s]
        candidates = table.get((e, bound[0][0], bound[0][1]), []) if bound else db[1][e]
        for t in candidates:
            if all(t[p] == d for p, d in bound) and all(x in s or ok(x, t[p]) for p, x in enumerate(args)):
                s2 = dict(s); fine = True
                for p, x in enumerate(args):
                    if s2.setdefault(x, t[p]) != t[p]: fine = False; break
                if fine and go(rest, s2): return True
        return False
    return go(list(range(len(atoms))), dict(s))

def random_db(rnd, A=None):
    db = None
    while db is None:
        db = random_database(rnd, R.SCHEMA, max_atoms=4, max_copies=2, inhabited=sorted(A) if A else None)
    return db

# ---------- thin databases ----------

def thin_db(A, roots, depth, rnd, path=None, budget=150000):
    """A database with the inhabited atoms A, a spare element for every atom and a root element
    for every atom in `roots`.  Every element within `depth` tuples of a root stands, for every
    column type that it has, in exactly one tuple of that column, and the other components of
    the tuple are new elements.  Beyond that depth the tuples are completed with spares.  The
    new elements get random atoms, except that the first root follows `path`, a refutation path
    as in layers_rungs_0_to_2.py: the element for step k of the path gets, in the tuple of the
    step, the next atom of the path.  Returns None if more than `budget` elements are needed."""
    S = R.SCHEMA; order = sorted(A); kinds = list(order); spare = {b: i for i, b in enumerate(order)}
    col = lambda e, l: [b for b in order if (S[e][l] >> b) & 1]
    rels = {e: set(itertools.product(*[[spare[b] for b in col(e, l)] for l in range(len(S[e]))])) for e in S}
    queue = []; ids = []
    for n, b in enumerate(roots):
        kinds.append(b); ids.append(len(kinds) - 1)
        queue.append((ids[-1], None, 0, 0 if (n == 0 and path) else None))
    while queue:
        c, made, d, k = queue.pop()
        for e in sorted(S):
            for i, t in enumerate(S[e]):
                if not (t >> kinds[c]) & 1 or made == (e, i): continue
                tup = [None] * len(S[e]); tup[i] = c
                for l in range(len(S[e])):
                    if l == i: continue
                    if d == depth: tup[l] = spare[rnd.choice(col(e, l))]; continue
                    on_path = k is not None and k < len(path) - 1 and path[k][1:] == (e, i, l)
                    kinds.append(path[k + 1][0] if on_path else rnd.choice(col(e, l)))
                    tup[l] = len(kinds) - 1
                    queue.append((tup[l], (e, l), d + 1, k + 1 if on_path else None))
                rels[e].add(tuple(tup))
        if len(kinds) > budget: return None, None
    return (kinds, rels, {}), ids

def unravelling(db, starts, depth, rnd):
    """The part within `depth` tuples of the roots of a grown database that is mapped into the
    database db: the roots go to the elements `starts`, and the tuple that an element makes in
    a column is a copy of a tuple of db through its image.  Returns the image of every element."""
    S = R.SCHEMA; kinds = []; image = []; rels = {e: set() for e in S}; table = index(db); queue = []
    for d in starts: kinds.append(db[0][d]); image.append(d); queue.append((len(kinds) - 1, None, 0))
    while queue:
        c, made, level = queue.pop()
        if level == depth: continue
        for e in sorted(S):
            for i, t in enumerate(S[e]):
                if not (t >> kinds[c]) & 1 or made == (e, i): continue
                source = rnd.choice(sorted(table[e, i, image[c]])); tup = [None] * len(S[e]); tup[i] = c
                for l in range(len(S[e])):
                    if l == i: continue
                    kinds.append(db[0][source[l]]); image.append(source[l]); tup[l] = len(kinds) - 1
                    queue.append((tup[l], (e, l), level + 1))
                rels[e].add(tuple(tup))
    return (kinds, rels, {}), image

BUDGET = 25000          # elements of a grown database; `main` sets it for every schema
FULL = 150000           # elements of a finite database with the depth of Lemma 7

def grown(A, depth, rnd, rule=None, least=None):
    """A grown database with a root for every atom in A, cut off below the given depth: the
    elements at that depth make no tuples.  `rule` may fix the atom of a column of a new
    tuple; it sees the labels (extensional, column) of the edges from the tuple upwards.
    If a level would bring the database above BUDGET elements, it is cut off above that
    level, provided that at least `least` levels are complete; otherwise the result is None."""
    S = R.SCHEMA; order = sorted(A); kinds = []; rels = {e: set() for e in S}
    col = lambda e, l: [b for b in order if (S[e][l] >> b) & 1]
    level = []; cache = {'levels': depth}
    for b in order: kinds.append(b); level.append((len(kinds) - 1, None, ()))
    for done in range(depth):
        mark = len(kinds); added = []; below = []
        for c, made, up in level:
            for e in sorted(S):
                for i, t in enumerate(S[e]):
                    if not (t >> kinds[c]) & 1 or made == (e, i): continue
                    tuple_up = ((e, i),) + up; tup = [None] * len(S[e]); tup[i] = c
                    for l in range(len(S[e])):
                        if l == i: continue
                        b = rule(e, i, l, list(tuple_up)) if rule else None
                        kinds.append(rnd.choice(col(e, l)) if b is None else b)
                        tup[l] = len(kinds) - 1
                        below.append((tup[l], (e, l), (((e, l),) + tuple_up)[:12]))
                    added.append((e, tuple(tup)))
            if len(kinds) > BUDGET: break
        if len(kinds) > BUDGET:
            if least is None or done < least: return None
            del kinds[mark:]; cache['levels'] = done
            break
        for e, t in added: rels[e].add(t)
        level = below
    return kinds, rels, cache

def finite_db(A, depth, levels, rule=None, named=(), limit=20000):
    """The finite database of Lemma 7.  A state is what the history of an element of a grown
    database says about the element and about `depth` makers above it: for each of them the
    atom and how it was made, as a root (with the name of a visible variable or None) or in
    column l of a tuple of e that was made from column i.  The grown database has a root for
    every atom in A and a root for every pair (name, atom) in `named`; `rule` may fix the atom
    of a new element from the extensional, the two columns, the labels upwards and the state
    of the maker.  The elements are the pairs of a state and a level modulo `levels`; a tuple
    has its maker on one level and the elements made in it on the next.  Returns the database
    and the elements for the names, or None if there would be more than `limit` elements."""
    S = R.SCHEMA; order = sorted(A)
    col = lambda e, l: [b for b in order if (S[e][l] >> b) & 1]
    def labels(info, record):
        out = []
        for how in (info,) + tuple(entry[1] for entry in record):
            if how[0] == 'root': break
            out += [(how[0], how[1]), (how[0], how[2])]
        return out
    roots = [(b, ('root', None), ()) for b in order] + [(b, ('root', v), ()) for v, b in named]
    number = {}; todo = []; made = []
    for state in roots:
        if state not in number: number[state] = len(number); todo.append(state)
    while todo:
        state = todo.pop(); b, info, record = state
        for e in sorted(S):
            for i, t in enumerate(S[e]):
                if not (t >> b) & 1 or (info[0] != 'root' and info[:2] == (e, i)): continue
                up = [(e, i)] + labels(info, record); tup = [None] * len(S[e]); tup[i] = state
                for l in range(len(S[e])):
                    if l == i: continue
                    atom = rule(e, i, l, up, state) if rule else None
                    child = (col(e, l)[0] if atom is None else atom, (e, l, i), (((b, info),) + record)[:depth])
                    if child not in number: number[child] = len(number); todo.append(child)
                    tup[l] = child
                made.append((e, i, tuple(tup)))
        if len(number) * levels > limit: return None, None
    kinds = [state[0] for state in sorted(number, key=number.get) for _ in range(levels)]
    rels = {e: set() for e in S}
    for e, i, tup in made:
        for n in range(levels):
            rels[e].add(tuple(number[st] * levels + (n if c == i else (n + 1) % levels) for c, st in enumerate(tup)))
    return (kinds, rels, {}), {v: number[(b, ('root', v), ())] * levels for v, b in named}

def path_rule(path, name):
    """The rule that lets the root with the given name follow a refutation path of
    layers_rungs_0_to_2.py: the element for step k gives the next atom of the path to the
    column of the step, in the tuple that it makes for the step."""
    def position(state):
        b, info, record = state
        if info[0] == 'root': return 0 if info[1] == name else None
        if not record: return None
        k = position((record[0][0], record[0][1], record[1:]))
        if k is None or k >= len(path) - 1: return None
        e, j, l = path[k][1:]
        return k + 1 if info == (e, l, j) else None
    def rule(e, i, l, up, state):
        k = position(state)
        if k is not None and k < len(path) - 1 and path[k][1:] == (e, i, l): return path[k + 1][0]
    return rule

# ---------- queries without a visible variable ----------

def incidence(q):
    """For every variable the pairs (index of an atom, column) in which it stands."""
    inc = {x: [] for x in variables(q)}
    for i, (_, args) in enumerate(q[0]):
        for c, x in enumerate(args): inc[x].append((i, c))
    return inc

def fitting(q, A):
    """For every variable the atoms in A that fit it: they satisfy its literals and lie in the
    types of the columns in which it stands."""
    atoms, lits, _ = q; S = R.SCHEMA
    return {x: [b for b in sorted(A) if all((t >> b) & 1 for t in lits.get(x, []))
                and all((S[atoms[i][0]][c] >> b) & 1 for i, c in where)]
            for x, where in incidence(q).items()}

def open_edges(q, A):
    """The pairs (atom, column) such that some inhabited atom of the column type does not fit
    the argument in that column."""
    fit = fitting(q, A); S = R.SCHEMA
    return [(i, c) for i, (e, args) in enumerate(q[0]) for c, x in enumerate(args)
            if any((S[e][c] >> b) & 1 and b not in fit[x] for b in A)]

def side(q, i, c):
    """The variables on the side of the argument in column c of atom i."""
    atoms = q[0]; inc = incidence(q)
    seen = {atoms[i][1][c]}; todo = [atoms[i][1][c]]; used = {i}
    while todo:
        x = todo.pop()
        for k, _ in inc[x]:
            if k in used: continue
            used.add(k)
            for y in atoms[k][1]:
                if y not in seen: seen.add(y); todo.append(y)
    return seen

def boolean_type(q, A):
    """The disjunction over all roots v of 'ex v. l(tree from v)', for a tree query without a
    visible variable: some variable has a fitting atom, and no open edge points away from it."""
    fit = fitting(q, A); sides = [side(q, i, c) for i, c in open_edges(q, A)]
    return any(fit[v] and all(v in s for s in sides) for v in variables(q))

def diverging(q, A):
    """The pairs of open edges that point away from each other."""
    edges = open_edges(q, A); sides = {ed: side(q, *ed) for ed in edges}
    return [(a, b) for a, b in itertools.combinations(edges, 2) if not sides[a] & sides[b]]

class Game:
    """Grown databases with the inhabited atoms A: every element stands, for every column type
    that it has, in exactly one tuple of that column; it was made in one of these tuples, and
    it makes the others, with new elements in the other columns.  A match of a separated tree
    query has a topmost element, and below it every atom lies in a tuple made by the image of
    the variable through which the atom is reached.  A pattern (w, came) is the part of the
    query that hangs at the variable w when it is reached through the atom `came`."""

    def __init__(self, q, A):
        self.atoms, self.lits, _ = q; self.S = R.SCHEMA; self.A = sorted(A)
        self.inc = incidence(q)
        self.col = {(e, l): [b for b in self.A if (t >> b) & 1] for e, types in self.S.items() for l, t in enumerate(types)}
        self.ports = {b: [p for p in sorted(self.col) if b in self.col[p]] for b in self.A}
        self.base = [(v, None) for v in sorted(self.inc)]

    def options(self, b, made, pattern):
        """None if the pattern fails at an element with the atom b that was made in the port
        `made`, whatever lies below.  Otherwise the ways to make it fail: a port of the
        element, a column of the tuple there, and the pattern that must fail in that column."""
        w, came = pattern
        if not all((t >> b) & 1 for t in self.lits.get(w, [])): return None
        res = []
        for i, c in self.inc[w]:
            if i == came: continue
            e, args = self.atoms[i]
            if b not in self.col[e, c] or (e, c) == made: return None
            res.extend(((e, c), l, (args[l], i)) for l in range(len(args)) if l != c)
        return res

    def avoidable(self, b, made, pattern):
        """Whether one pattern can be made to fail at one element."""
        opts = self.options(b, made, pattern)
        return opts is None or any(self.avoidable(b2, (e, l), sub) for (e, c), l, sub in opts for b2 in self.col[e, l])

    def must(self):
        """Whether the query holds in every grown database: the greatest set of states (atom,
        port in which the element was made, patterns that must fail at it) from which the
        tuples can be chosen so that these patterns and the query from every root fail, with
        all elements below again in such states.  The query must hold iff some root is not in
        this set."""
        states = {(b, None, frozenset()) for b in self.A}
        for (e, l), column in self.col.items():
            hang = [(args[l], i) for i, (e2, args) in enumerate(self.atoms) if e2 == e]
            for r in range(len(hang) + 1):
                for F in itertools.combinations(hang, r):
                    states.update((b, (e, l), frozenset(F)) for b in column)
        safe = set(states)
        def ok(state):
            b, made, F = state; live = []
            for pattern in sorted(F, key=repr) + self.base:
                opts = self.options(b, made, pattern)
                if opts is None: continue
                if not opts: return False
                live.append(opts)
            free = [(e, c, l) for e, c in self.ports[b] if (e, c) != made for l in range(len(self.S[e])) if l != c]
            def feasible(demand):
                return all(any((b2, (e, l), frozenset(demand.get((e, c, l), ()))) in safe for b2 in self.col[e, l])
                           for e, c, l in free)
            def go(k, demand):
                if not feasible(demand): return False
                if k == len(live): return True
                for (e, c), l, sub in live[k]:
                    extended = dict(demand); extended[e, c, l] = demand.get((e, c, l), frozenset()) | {sub}
                    if go(k + 1, extended): return True
                return False
            return go(0, {})
        changed = True
        while changed:
            changed = False
            for state in sorted(safe, key=repr):
                if not ok(state): safe.discard(state); changed = True
        return not all((b, None, frozenset()) in safe for b in self.A)

def between(q, i1, i2):
    """The variables x_1, ..., x_k and the atoms H_1, ..., H_{k-1} on the way from atom i1 to
    atom i2 in a tree query."""
    atoms = q[0]; inc = incidence(q)
    def walk(i, came, xs, hs):
        for x in atoms[i][1]:
            if x == came: continue
            for k, _ in inc[x]:
                if k == i: continue
                if k == i2: return xs + [x], hs
                found = walk(k, x, xs + [x], hs + [k])
                if found: return found
        return None
    return walk(i1, None, [], [])

def strategy(q, A, pair):
    """The rule of the proof of Theorem 3 for two open edges that point away from each other.
    It returns the case of the proof and a function that gives the atom of a column of a new
    tuple, or None where any atom will do.  Case 1: the two edges lie at one atom or in
    different columns or extensionals.  Case 2: same extensional and column, entered from the
    path between them through different columns.  Case 3: entered through the same column."""
    atoms = q[0]; S = R.SCHEMA; fit = fitting(q, A)
    (i1, m1), (i2, m2) = pair
    bad = lambda i, m: next(b for b in sorted(A) if (S[atoms[i][0]][m] >> b) & 1 and b not in fit[atoms[i][1][m]])
    g1, g2 = atoms[i1][0], atoms[i2][0]; c1, c2 = bad(i1, m1), bad(i2, m2)
    if i1 == i2 or (g1, m1) != (g2, m2):
        def rule(e, maker, l, up):
            if e == g1 and l == m1 and maker != m1: return c1
            if e == g2 and l == m2 and maker != m2: return c2
        return 'Case 1', rule
    xs, hs = between(q, i1, i2); k = len(xs)
    j1, j2 = atoms[i1][1].index(xs[0]), atoms[i2][1].index(xs[-1])
    if j1 != j2:
        def rule(e, maker, l, up):
            if e == g1 and l == m1 and maker == j1: return c1
            if e == g1 and l == m1 and maker == j2: return c2
        return 'Case 2', rule
    labels = [(g1, j1)]
    for n, h in enumerate(hs):
        labels += [(atoms[h][0], atoms[h][1].index(xs[n])), (atoms[h][0], atoms[h][1].index(xs[n + 1]))]
    labels.append((g1, j1))
    assert len(labels) == 2 * k and labels[k - 1] != labels[k]
    tail = labels[::-1][:k]
    def rule(e, maker, l, up):
        if e == g1 and l == m1 and maker == j1: return c2 if up[:k] == tail else c1
    return 'Case 3', rule

def boolean_query(rnd, props, forward):
    """A random tree query without a visible variable and with at most four atoms; with
    `forward` it is separated."""
    while True:
        tree = R.random_root(rnd, props, forward=forward, depth=3, least=1)
        if R.size(tree) > 4: continue
        _, (atoms, lits) = R.flat({'x': tree})
        q = (atoms, {x: list(ts) for x, ts in lits.items() if ts}, [])
        if not forward or separated(q): return q

def entry_query(rnd):
    """A separated tree query without a visible variable for the last case of the proof of
    Theorem 3: two atoms of one extensional at the ends of a chain of one or two atoms, entered
    from the chain through the same column, with opposite literals on the variables z1 and z2
    in another column."""
    S = R.SCHEMA; W = ttc.W
    while True:
        e = rnd.choice(sorted(S)); j, m = rnd.sample(range(len(S[e])), 2)
        k = rnd.choice((2, 2, 3)); count = itertools.count(1)
        xs = [f"x{i}" for i in range(1, k + 1)]
        atom = lambda ext, fixed: (ext, tuple(fixed.get(l) or f"y{next(count)}" for l in range(len(S[ext]))))
        atoms = [atom(e, {j: xs[0], m: 'z1'})]
        for i in range(k - 1):
            h = rnd.choice(sorted(S)); c1, c2 = rnd.sample(range(len(S[h])), 2)
            atoms.append(atom(h, {c1: xs[i], c2: xs[i + 1]}))
        atoms.append(atom(e, {j: xs[-1], m: 'z2'}))
        t = W.sym[rnd.choice('abc')]
        q = (atoms, {'z1': [t], 'z2': [W.neg(t)]}, [])
        if separated(q): return q

# ---------- the checks ----------

def check_matcher(rnd, props, n):
    cases = 0
    for _ in range(n):
        q = random_query(rnd, props, ['x'], most=3)
        db = None
        while db is None: db = random_database(rnd, R.SCHEMA, max_atoms=3, max_copies=2)
        f = formula(q)
        for d in range(len(db[0])):
            assert matches(q, db, {'x': d}) == projection_holds(f, ['x'], db, {'x': d}); cases += 1
    return cases

def check_fold_in_thin(rnd, props, n, most):
    counts = dict(cases=0, hold=0, degenerate=0, unravelled=0, carried=0)
    while counts['cases'] < n:
        q = random_query(rnd, props, ['x'], most)
        qf, reason = fold(q)
        A = R.sample_sets(rnd, 1, most=4)[0]; beta = rnd.choice(A)
        db, ids = thin_db(A, [beta], len(q[0]), rnd)
        if db is None: continue
        assert satisfies_schema(db, R.SCHEMA)
        value = matches(q, db, {'x': ids[0]})
        assert value == (qf is not None and matches(qf, db, {'x': ids[0]}))
        counts['cases'] += 1; counts['hold'] += value; counts['degenerate'] += qf is None
        db = random_db(rnd)                                        # Lemma 5(b): a grown database over a given one
        for d in range(len(db[0])):
            grown_db, image = unravelling(db, [d], len(q[0]), rnd)
            assert all(tuple(image[c] for c in t) in db[1][e] for e, tuples in grown_db[1].items() for t in tuples)
            value = matches(q, grown_db, {'x': 0})
            assert value == (qf is not None and matches(qf, grown_db, {'x': 0}))
            if value: assert matches(qf, db, {'x': d})
            counts['unravelled'] += 1; counts['carried'] += value
    return counts

def new_counts():
    return dict(queries=0, folded=0, models=0, empty=0, empty_models=0, forest=0, forest_models=0, outside=0, sound=0,
                cyclic=0, cyclic_models=0, gain=0, refuted=0, skipped=0, finite=0, large=0, full=0, deep=0, reasons={})

def theorem_case(q, rnd, per_query, counts):
    """One query with a visible variable in every component: Theorem 4, Corollary 2 and
    Proposition 6 at sampled abstract models."""
    atoms, lits, V = q; S = R.SCHEMA
    counts['queries'] += 1
    qf, reason = fold(q)
    if qf is not None:
        assert separated(qf); reason = shape(qf); counts['folded'] += not same_query(qf, q)
    repeated = any(len(set(args)) < len(args) for _, args in atoms)
    L = None
    if not repeated and shape(q) == 'cycle' and len(atoms) <= 5:
        L = R.evaluator(lower(formula(q), set(V), S)); counts['cyclic'] += 1
    depth = max(len(group) for group in components(q)[0])
    if reason == 'tree':
        counts['forest'] += 1; ts = trees(qf)
        lo = {v: R.evaluator(R.ell(ts[v], v, itertools.count(1))) for v in V}
        Lf = R.evaluator(lower(formula(qf), set(V), S))
        for _ in range(3):                                         # the closed forms are lower types of the query
            db = random_db(rnd); A = set(db[0])
            for image in itertools.product(range(len(db[0])), repeat=len(V)):
                if all(lo[v](A, {v: db[0][d]}) for v, d in zip(V, image)):
                    assert matches(q, db, dict(zip(V, image))); counts['sound'] += 1
    else:
        counts['empty'] += 1; counts['reasons'][reason] = counts['reasons'].get(reason, 0) + 1
    for A in R.sample_sets(rnd, per_query, most=4):
        for image in itertools.product(A, repeat=len(V)):
            counts['models'] += 1
            alpha = dict(zip(V, image)); path = None; best = False; order = V
            if reason == 'tree':
                failing = [v for v in V if not lo[v](A, {v: alpha[v]})]
                best = not failing
                assert Lf(A, alpha) == best                         # the calculus on the folding
                counts['forest_models'] += 1
            else:
                counts['empty_models'] += 1
            if L is not None:                                       # the calculus on a query with a cycle
                assert not L(A, alpha); counts['cyclic_models'] += 1; counts['gain'] += best
            if best: continue
            if reason == 'tree':
                counts['outside'] += 1
                path = R.refutation(ts[failing[0]], alpha[failing[0]], A)
                order = [failing[0]] + [v for v in V if v != failing[0]]
            db, ids = thin_db(A, [alpha[v] for v in order], depth, rnd, path)
            if db is None: counts['skipped'] += 1; continue
            s = dict(zip(order, ids))
            assert satisfies_schema(db, S) and set(db[0]) == set(A)
            assert not matches(q, db, s)
            if qf is not None: assert not matches(qf, db, s)
            counts['refuted'] += 1
            if counts['refuted'] % 10 == 0:                         # Lemma 7: a finite database
                named = [(v, alpha[v]) for v in order]
                db, at = finite_db(A, len(atoms) + 1, len(variables(q)) + 1, path_rule(path, order[0]) if path else None, named)
                if db is None: counts['large'] += 1; continue
                assert satisfies_schema(db, S) and set(db[0]) == set(A) and len(set(at.values())) == len(V)
                assert not matches(q, db, at); counts['finite'] += 1
                if counts['finite'] % 3 == 0:                       # with the depth that the lemma states
                    full = (len(path) - 1 if path else 0) + len(variables(q)) + len(atoms)
                    db, at = finite_db(A, full, len(variables(q)) + 1, path_rule(path, order[0]) if path else None, named, FULL)
                    if db is None: counts['deep'] += 1; continue
                    assert satisfies_schema(db, S) and set(db[0]) == set(A) and not matches(q, db, at); counts['full'] += 1

def check_theorem(rnd, props, n, per_query, most):
    plain, copied, split, same = new_counts(), new_counts(), new_counts(), new_counts()
    width = max(len(types) for types in R.SCHEMA.values())
    for _ in range(n):
        V = ['x'] if rnd.random() < 0.8 else ['x1', 'x2']
        q = random_query(rnd, props, V, most)
        theorem_case(q, rnd, per_query, plain)
        qf, _ = fold(q)
        if qf is not None and shape(qf) == 'tree':
            for _ in range(3):
                q2 = unfold(rnd, qf, rnd.randrange(1, 4) if width == 2 else 1)
                assert same_query(fold(q2)[0], qf)
                theorem_case(q2, rnd, per_query, copied)
            if V == ['x'] and rnd.random() < 0.5:
                q3 = split_visible(rnd, qf)
                if q3 is not None:
                    assert fold(q3) == (None, 'visible variables identified')
                    q4 = substitute(q3, 'x2', 'x1'); assert same_query(fold(q4)[0], substitute((qf[0], qf[1], ['x1', 'x']), 'x', 'x1'))
                    theorem_case(q3, rnd, per_query, split); theorem_case(q4, rnd, per_query, same)
        if len(V) == 2:
            theorem_case(substitute(q, 'x2', 'x1'), rnd, per_query, same)
    return plain, copied, split, same

def check_boolean(rnd, props, n, per_query, most):
    S = R.SCHEMA; sets = R.all_sets()
    counts = dict(queries=0, separated=0, changed=0, empty=0, empty_sets=0, trees=0, sets=0, must=0, held=0, roots=0,
                  unfit=0, grown=0, deep=0, skipped=0, searched=0, found=0, chains=0, finite=0, large=0, full=0, toodeep=0, kinds={})
    for number in range(n):
        chain = number % 5 == 4
        if number % 5 == 0: q = boolean_query(rnd, props, True)
        elif number % 5 == 1: q = boolean_query(rnd, props, False)
        elif number % 5 == 2:
            q0 = boolean_query(rnd, props, True); q = unfold(rnd, q0, rnd.randrange(1, 3))
            assert same_query(fold(q)[0], q0)
        elif number % 5 == 3:
            q = random_query(rnd, props, ['x'], most); q = (q[0], q[1], [])
        else:
            q = entry_query(rnd); counts['chains'] += 1
        counts['queries'] += 1; counts['separated'] += separated(q)
        qf, reason = fold(q)
        if qf is None or not acyclic(qf):                           # must hold nowhere
            counts['empty'] += 1
            for A in rnd.sample(sets, 2):
                db = grown(A, len(q[0]) + 1, rnd, least=2)
                if db is None: counts['skipped'] += 1; continue
                assert not matches(q, db, {}); counts['empty_sets'] += 1
                db, _ = finite_db(A, len(q[0]) + 1, len(variables(q)) + 1)             # Lemma 7
                if db is None: counts['large'] += 1; continue
                assert satisfies_schema(db, S) and set(db[0]) == set(A) and not matches(q, db, {}); counts['finite'] += 1
            continue
        counts['trees'] += 1; counts['changed'] += not same_query(qf, q)
        hy = hyper(qf); vs = variables(qf)
        calculus = R.evaluator(lower(formula(qf), set(), S))
        for A in rnd.sample(sets, per_query):
            counts['sets'] += 1
            closed = boolean_type(qf, A); game = Game(qf, A)
            refutations = {(v, b): R.refutation(R.reroot(hy, v), b, A) for v in vs for b in A}
            assert closed == any(r is None for r in refutations.values())      # the closed form, root by root
            assert closed == calculus(A)                                       # Proposition 5
            for (v, b), r in refutations.items():                              # the game for one root
                assert game.avoidable(b, None, (v, None)) == (r is not None); counts['roots'] += 1
            assert game.must() == closed                                       # Theorem 3
            if closed:
                counts['must'] += 1
                for _ in range(2):
                    assert matches(q, random_db(rnd, A), {}); counts['held'] += 1
                continue
            if not all(fitting(qf, A).values()):                               # some variable fits no inhabited atom
                counts['unfit'] += 1
                assert not matches(qf, random_db(rnd, A), {})
                db = grown(A, len(qf[0]) + 1, rnd, least=2)
                if db is None: counts['skipped'] += 1
                else: assert not matches(q, db, {})
                continue
            pairs = diverging(qf, A); assert pairs
            for pair in (pairs[:4] if chain else rnd.sample(pairs, min(2, len(pairs)))):
                kind, rule = strategy(qf, A, pair)
                db = grown(A, len(qf[0]) + 3, rnd, rule, least=len(qf[0]) + 1)
                if db is None: counts['skipped'] += 1; continue
                assert set(db[0]) == set(A) and not matches(qf, db, {}) and not matches(q, db, {})
                counts['grown'] += 1; counts['deep'] += db[2]['levels'] == len(qf[0]) + 3
                counts['kinds'][kind] = counts['kinds'].get(kind, 0) + 1
                if counts['grown'] % 3: continue
                db, _ = finite_db(A, len(q[0]) + 1, len(variables(q)) + 1,              # Lemma 7
                                  lambda e, i, l, up, state, rule=rule: rule(e, i, l, up))
                if db is None: counts['large'] += 1; continue
                assert satisfies_schema(db, S) and set(db[0]) == set(A)
                assert not matches(qf, db, {}) and not matches(q, db, {}); counts['finite'] += 1
                full = len(qf[0]) + len(variables(q)) + len(q[0])                       # with the depth that the lemma states
                db, _ = finite_db(A, full, len(variables(q)) + 1, lambda e, i, l, up, state, rule=rule: rule(e, i, l, up), (), FULL)
                if db is None: counts['toodeep'] += 1; continue
                assert satisfies_schema(db, S) and set(db[0]) == set(A) and not matches(q, db, {}); counts['full'] += 1
            if counts['sets'] % 4 == 0:                                        # a finite database, by search
                counts['searched'] += 1
                counts['found'] += R.search(R.reroot(hy, vs[0]), A, rnd, 300) is not None
    return counts

def check_examples(rnd, nm):
    W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); sets = R.all_sets(); S = R.SCHEMA
    models = [(A, beta) for A in sets for beta in A]
    print("  8. examples; e has the column types (a, b) and f has (c, a)")
    examples = [('two atoms on two variables', ([('e', ('x', 'y')), ('f', ('y', 'x'))], {}, ['x'])),
                ('a cycle of four atoms', ([('e', ('x', 'y')), ('f', ('y', 'z')), ('e', ('z', 'w')), ('f', ('w', 'x'))], {}, ['x'])),
                ('a cycle that folds away', ([('e', ('x', 'y')), ('e', ('x', 'v')), ('f', ('y', 'z')), ('f', ('v', 'z'))], {}, ['x'])),
                ('the backward step', ([('e', ('x', 'y')), ('e', ('v', 'y'))], {'v': [c]}, ['x'])),
                ('a cycle and a repeated argument', ([('e', ('x', 'y')), ('e', ('z', 'y')), ('f', ('z', 'x'))], {}, ['x']))]
    for name, q in examples:
        qf, reason = fold(q)
        L = lower(formula(q), {'x'}, S); run = R.evaluator(L)
        print(f"     {name}:   {show(formula(q), nm)}")
        if qf is None: print(f"       the folding is degenerate ({reason}); L = {show(L, nm)}")
        else:
            reason = shape(qf)
            print(f"       folding: {show(formula(qf), nm)}, {reason if reason != 'tree' else 'a tree query'}; L = {show(L, nm)}")
        if reason == 'tree':
            tree = trees(qf)['x']; lo = R.evaluator(R.ell(tree, 'x', itertools.count(1)))
            print(f"       best lower type: {show(R.ell(tree, 'x', itertools.count(1)), nm)}")
        holds_in = gain = 0
        for A, beta in models:
            best = reason == 'tree' and lo(A, {'x': beta})
            holds_in += best; gain += best and not run(A, {'x': beta})
            assert best or not run(A, {'x': beta})
            if best: continue
            path = R.refutation(tree, beta, A) if reason == 'tree' else None
            db, ids = thin_db(A, [beta], len(q[0]), rnd, path)
            assert satisfies_schema(db, S) and not matches(q, db, {'x': ids[0]})
        for _ in range(100):
            db = random_db(rnd); A = set(db[0])
            assert all(matches(q, db, {'x': d}) for d in range(len(db[0])) if reason == 'tree' and lo(A, {'x': db[0][d]}))
        print(f"       the best lower type holds in {holds_in} of the {len(models)} abstract models, the type of the calculus in "
              f"{holds_in - gain}; every other model is refuted by a thin database")
    booleans = [('the chain of Example 1', ([('e', ('x', 'y')), ('f', ('y', 'z'))], {'z': [b]}, [])),
                ('two siblings', ([('e', ('x', 'y')), ('e', ('x', 'v'))], {'y': [c], 'v': [a]}, [])),
                ('two successors', ([('e', ('x', 'y')), ('f', ('x', 'v')), ('e', ('v', 'w'))], {'y': [c], 'w': [W.neg(c)]}, []))]
    for name, q in booleans:
        qf, _ = fold(q); calculus = R.evaluator(lower(formula(q), set(), S)); kinds = {}; best = both = unfit = 0
        hy = hyper(qf); vs = variables(qf); roots = {v: 0 for v in vs}
        print(f"     {name}:   {show(formula(q), nm)}")
        if not same_query(qf, q): print(f"       folding: {show(formula(qf), nm)}")
        for A in sets:
            closed = boolean_type(qf, A)
            assert Game(qf, A).must() == closed and (closed or not calculus(A))
            best += closed; both += closed and calculus(A)
            for v in vs: roots[v] += any(R.refutation(R.reroot(hy, v), beta, A) is None for beta in A)
            if closed:
                assert matches(q, random_db(rnd, A), {})
            elif all(fitting(qf, A).values()):
                for pair in diverging(qf, A):
                    kind, rule = strategy(qf, A, pair); db = grown(A, len(qf[0]) + 3, rnd, rule, least=len(qf[0]) + 1)
                    assert not matches(q, db, {}); kinds[kind] = kinds.get(kind, 0) + 1
            else:
                unfit += 1; assert not matches(q, grown(A, len(qf[0]) + 3, rnd, least=len(qf[0]) + 1), {})
        cases = ', '.join(f"{k} {v}" for k, v in sorted(kinds.items()))
        by_root = ', '.join(f"{v} {roots[v]}" for v in vs)
        print(f"       the best lower type holds for {best} of the {len(sets)} sets of atoms (by root: {by_root}), the type of the "
              f"calculus for {both}; the game agrees for all sets; outside, {unfit} sets have no fitting atom for some variable"
              + (f", and grown databases have no match in the cases of the proof: {cases}" if kinds else ""))
    q1 = ([('e', ('x', 'y'))], {'x': [c], 'y': [c]}, []); q2 = ([('e', ('u', 'v'))], {'u': [c], 'v': [W.neg(c)]}, [])
    union = (q1[0] + q2[0], {**q1[1], **q2[1]}, []); must = neither = 0
    for A in sets:
        value = Game(union, A).must()
        assert value == any((a >> beta) & (c >> beta) & 1 for beta in A)
        must += value; neither += value and not Game(q1, A).must() and not Game(q2, A).must()
    print(f"     the game on a disjunction: 'some a in c has a successor in c' or 'some a in c has a successor outside c' must hold "
          f"for {must} sets, and for {neither} of them neither disjunct must hold")

def report(label, r):
    why = ', '.join(f"{k} {v}" for k, v in sorted(r['reasons'].items()))
    text = f"{r['queries']} queries{label}, {r['folded']} changed by folding"
    if r['empty']:
        text += (f"; {r['empty']} with an empty must ({why}), false at the roots of a thin database in all "
                 f"{r['empty_models']} abstract models")
    return text + (f"; {r['forest']} fold to forests of tree queries: the closed forms agree with the calculus on the folding "
                   f"and imply the query at {r['sound']} assignments in random databases, and of {r['forest_models']} abstract "
                   f"models {r['outside']} are outside them, all refuted by a thin database")

def main():
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
    props = [a, b, c, W.neg(a), W.neg(b), W.neg(c)]
    schemas = [("e(a,b), f(c,a)", {'e': (a, b), 'f': (c, a)}, 400, 4, 25000),
               ("e(a,a), f(a,b)", {'e': (a, a), 'f': (a, b)}, 400, 4, 25000),
               ("e(a,b), f(c,a), g(b,c,a)", {'e': (a, b), 'f': (c, a), 'g': (b, c, a)}, 150, 3, 60000)]
    global BUDGET
    for idx, (name, S, n, most, BUDGET) in enumerate(schemas):
        R.SCHEMA = S; rnd = random.Random(2028 + idx)
        print(f"schema {name}: {len(R.all_sets())} admissible sets of atoms")
        print(f"  1. matcher: {check_matcher(rnd, props, 150)} elements, no difference")
        r = check_fold_in_thin(rnd, props, 300, most)
        print(f"  2. thin databases: {r['cases']} queries and roots, {r['degenerate']} with a degenerate folding; the query holds at "
              f"the root exactly if its folding does ({r['hold']}); the same at the roots of {r['unravelled']} grown databases "
              f"over random databases, where the folding then holds at the image of the root ({r['carried']})")
        plain, copied, split, same = check_theorem(rnd, props, n, 5, most)
        for r in (plain, copied, split, same): assert r['refuted'] + r['skipped'] == r['empty_models'] + r['outside']
        print(f"  3. and 4. Theorem 4: {report('', plain)}")
        print(f"  5. copied atoms: {report(' with a known folding', copied)}; Proposition 6: {plain['cyclic'] + copied['cyclic']} queries "
              f"with a cycle, the lower type of the calculus is false in all {plain['cyclic_models'] + copied['cyclic_models']} abstract "
              f"models, and the best lower type holds in {plain['gain'] + copied['gain']} of them")
        print(f"  6. two visible variables that the folding identifies: {split['queries']} queries, false at the roots of a thin "
              f"database in all {split['empty_models']} abstract models; with one value for both: {report('', same)}")
        assert split['empty'] == split['queries']
        skipped = plain['skipped'] + copied['skipped'] + split['skipped'] + same['skipped']
        r = check_boolean(rnd, props, n, 8, most)
        kinds = ', '.join(f"{k} {v}" for k, v in sorted(r['kinds'].items()))
        print(f"  7. Theorem 3: {r['queries']} queries without a visible variable, {r['separated']} separated, {r['chains']} of them "
              f"chains between two atoms of one extensional; {r['empty']} with a "
              f"degenerate or cyclic folding, no match in {r['empty_sets']} grown databases; {r['trees']} fold to tree queries, "
              f"{r['changed']} changed by folding: for {r['sets']} sets of atoms the closed form, the calculus and the game agree, "
              f"and so does the game for one root in {r['roots']} cases; the type holds for {r['must']} sets, and the query held in "
              f"{r['held']} random databases; outside, {r['unfit']} sets have no fitting atom for some variable, and {r['grown']} "
              f"grown databases by the rule of the proof have no match ({kinds}; {r['deep']} of them have three levels more than "
              f"the query has atoms, the others one or two); a search found a finite database without a match for "
              f"{r['found']} of {r['searched']} sets")
        print(f"     databases not built because they would be too large: {skipped + r['skipped']}")
        done = plain['finite'] + copied['finite'] + split['finite'] + same['finite']
        large = plain['large'] + copied['large'] + split['large'] + same['large']
        print(f"  9. Lemma 7: finite databases in which the query fails, for {done} of the abstract models of 3 to 6 at their "
              f"named elements and for {r['finite']} of the cases of 7; {large} and {r['large']} more would have over 20,000 elements; "
              f"with histories as deep as the lemma states, for {plain['full'] + copied['full'] + split['full'] + same['full']} and "
              f"{r['full']} of these, and {plain['deep'] + copied['deep'] + split['deep'] + same['deep']} and {r['toodeep']} more would "
              f"have over 150,000 elements")
        if idx == 0: check_examples(rnd, nm)
    print("all assertions passed")

if __name__ == '__main__':
    main()

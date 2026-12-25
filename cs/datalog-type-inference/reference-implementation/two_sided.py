"""Lower and upper types of Datalog programs under the exact-fit schema: the calculus of the
third addendum, with direct evaluation of programs and of type formulas in concrete databases.

Formulas are nested tuples over named element variables.  Programs use

    ('lit', x, t)                 the type proposition t (a bit mask of the current world) holds of x
    ('eq', x, y)                  x = y
    ('ext', e, args)              the extensional e applied to the variables args
    ('rel', r, args)              the relation variable r applied to the variables args
    ('and', f, g)   ('or', f, g)
    ('ex', y, f)                  exists y. f
    ('not', f)                    f without free relation variables
    ('def', r, params, body, rest)    [ r(params) == body ] rest; the free variables of body are
                                      among params
    ('true',)   ('false',)

and the type formulas that the calculus returns use, in place of 'ext',

    ('all', y, f)                 for all y. f, where y occurs in f only in type literals
    ('defs', table, rest)         simultaneous definitions; table is a tuple of (name, params, body)

Programs are in the normal form of the addendum.  Bound variables have names of their own: no
name is bound twice in a program and no bound name is also free.  The arguments of an atom are
pairwise distinct; `distinct` brings a program into this form, by writing a repeated argument
as a new variable with an equality.

Both types are computed for an index: the set V of visible variables and a renaming, which
records the equalities that have been solved (see `bound`).  The program is never rewritten;
the renaming is applied to the variables of a literal or an atom when a rule reaches it.  In a
type formula, unlike in a program, the arguments of a relation atom may coincide.  Types are
built with 'true' and 'false' simplified away, and a lower or upper relation whose body
contains no relation variable is replaced by that body (see `define`).  The witness rule (W)
for joins is optional: with WITNESS = False the calculus is still sound, and it goes through a
conjunction once.

A schema is a dict from extensional names to the tuple of their column types (bit masks).  A
database is a triple (atoms, rels, cache): atoms[d] is the index of the atom of element d in
the current world ttc.W, rels maps each extensional to its set of tuples, and cache is a dict
in which the evaluator keeps the fixpoints it has computed.  The database satisfies the schema
if every column of every extensional is exactly its type, which is formula (2) of the paper.
"""
import itertools
import ttc

TOP = ('true',); BOT = ('false',)

# ---------- building formulas ----------

def conj(f, g):
    if f == BOT or g == BOT: return BOT
    if f == TOP: return g
    if g == TOP: return f
    return ('and', f, g)

def disj(f, g):
    if f == TOP or g == TOP: return TOP
    if f == BOT: return g
    if g == BOT: return f
    return ('or', f, g)

def neg(f):
    if f == TOP: return BOT
    if f == BOT: return TOP
    if f[0] == 'lit': return ('lit', f[1], ttc.W.neg(f[2]))
    return ('not', f)

def conj_all(fs):
    r = TOP
    for f in fs: r = conj(r, f)
    return r

def exists(ys, f):
    for y in sorted(ys):
        if f not in (TOP, BOT): f = ('ex', y, f)
    return f

def forall(ys, f):
    for y in sorted(ys):
        if f != TOP: f = ('all', y, f)
    return f

def conjuncts(f):
    return conjuncts(f[1]) + conjuncts(f[2]) if f[0] == 'and' else [f]

def relations(f):
    """The relation variables that occur free in f."""
    k = f[0]
    if k == 'rel': return {f[1]}
    if k in ('and', 'or'): return relations(f[1]) | relations(f[2])
    if k in ('ex', 'all'): return relations(f[2])
    if k == 'not': return relations(f[1])
    if k == 'def': return (relations(f[3]) | relations(f[4])) - {f[1]}
    if k == 'defs': return (set().union(*[relations(b) for _, _, b in f[1]]) | relations(f[2])) - {nme for nme, _, _ in f[1]}
    return set()

_fresh = itertools.count()

def rename(f, m):
    """f with its free variables renamed by the dict m.  A bound variable of f whose name is a
    value of m gets a new name first (its old name with primes), so that no variable is captured."""
    k = f[0]
    if k == 'lit': return ('lit', m.get(f[1], f[1]), f[2])
    if k == 'eq': return ('eq', m.get(f[1], f[1]), m.get(f[2], f[2]))
    if k in ('ext', 'rel'): return (k, f[1], tuple(m.get(x, x) for x in f[2]))
    if k in ('and', 'or'): return (k, rename(f[1], m), rename(f[2], m))
    if k in ('ex', 'all'):
        y = f[1]; m = {x: v for x, v in m.items() if x != y}
        if y in m.values():
            taken = set(m.values()) | variables(f[2]); z = y + "'"
            while z in taken: z += "'"
            m[y] = z; y = z
        return (k, y, rename(f[2], m))
    if k == 'not': return ('not', rename(f[1], m))
    if k == 'def': return ('def', f[1], f[2], f[3], rename(f[4], m))
    if k == 'defs': return ('defs', f[1], rename(f[2], m))
    return f

def unfold(f, name, params, body):
    """f with every atom of the relation variable `name` replaced by its definition `body`."""
    k = f[0]
    if k == 'rel': return rename(body, dict(zip(params, f[2]))) if f[1] == name else f
    if k == 'and': return conj(unfold(f[1], name, params, body), unfold(f[2], name, params, body))
    if k == 'or': return disj(unfold(f[1], name, params, body), unfold(f[2], name, params, body))
    if k == 'ex': return exists([f[1]], unfold(f[2], name, params, body))
    if k == 'all': return forall([f[1]], unfold(f[2], name, params, body))
    if k == 'not': return neg(unfold(f[1], name, params, body))
    if k == 'def': return define(((f[1], f[2], unfold(f[3], name, params, body)),), unfold(f[4], name, params, body))
    if k == 'defs':
        return define(tuple((nme, ps, unfold(b, name, params, body)) for nme, ps, b in f[1]), unfold(f[2], name, params, body))
    return f

def define(table, rest):
    """[table] rest, simplified: a definition whose body uses no relation variable is replaced
    by its body wherever it is used, and definitions that are not used are dropped."""
    table = list(table)
    while True:
        closed = [d for d in table if not relations(d[2])]
        if not closed: break
        name, params, body = closed[0]
        table = [(nme, ps, unfold(b, name, params, body)) for nme, ps, b in table if nme != name]
        rest = unfold(rest, name, params, body)
    need = set(); todo = list(relations(rest)); defs = {nme: (ps, b) for nme, ps, b in table}
    while todo:
        r = todo.pop()
        if r in need or r not in defs: continue
        need.add(r); todo.extend(relations(defs[r][1]))
    table = tuple(d for d in table if d[0] in need)
    if not table: return rest
    if len(table) == 1: return ('def',) + table[0] + (rest,)
    return ('defs', table, rest)

def arguments(f):
    """The arguments of the atom f.  They must be pairwise distinct."""
    if len(set(f[2])) < len(f[2]): raise ValueError(f"repeated argument in {f}: apply distinct() first")
    return f[2]

def distinct(f, taken=None):
    """The program f with pairwise distinct arguments in every atom: a repeated argument x
    becomes a new variable x' with the conjunct x = x', under a quantifier for x'."""
    if taken is None: taken = variables(f)
    k = f[0]
    if k in ('ext', 'rel'):
        args = []; new = []
        for a in f[2]:
            if a in args:
                z = a + "'"
                while z in taken: z += "'"
                taken.add(z); new.append((a, z)); a = z
            args.append(a)
        g = (k, f[1], tuple(args))
        for a, z in new: g = ('and', g, ('eq', a, z))
        for a, z in new: g = ('ex', z, g)
        return g
    if k in ('and', 'or'): return (k, distinct(f[1], taken), distinct(f[2], taken))
    if k == 'ex': return ('ex', f[1], distinct(f[2], taken))
    if k == 'not': return ('not', distinct(f[1], taken))
    if k == 'def': return ('def', f[1], f[2], distinct(f[3], taken), distinct(f[4], taken))
    return f

def fv(f):
    """The free element variables of f."""
    k = f[0]
    if k in ('true', 'false'): return frozenset()
    if k == 'lit': return frozenset([f[1]])
    if k == 'eq': return frozenset([f[1], f[2]])
    if k in ('ext', 'rel'): return frozenset(f[2])
    if k in ('and', 'or'): return fv(f[1]) | fv(f[2])
    if k in ('ex', 'all'): return fv(f[2]) - {f[1]}
    if k == 'not': return fv(f[1])
    if k == 'def': return fv(f[4])
    if k == 'defs': return fv(f[2])
    raise ValueError(k)

def replace_eq(f, value):
    """f with every equality replaced by `value`.  Negated subformulas contain no equality."""
    k = f[0]
    if k == 'eq': return value
    if k == 'and': return conj(replace_eq(f[1], value), replace_eq(f[2], value))
    if k == 'or': return disj(replace_eq(f[1], value), replace_eq(f[2], value))
    if k == 'ex': return exists([f[1]], replace_eq(f[2], value))
    if k == 'all': return forall([f[1]], replace_eq(f[2], value))
    if k == 'def': return define(((f[1], f[2], replace_eq(f[3], value)),), replace_eq(f[4], value))
    if k == 'defs':
        return define(tuple((nm, ps, replace_eq(b, value)) for nm, ps, b in f[1]), replace_eq(f[2], value))
    return f

def only_typed(f, ys):
    """f with every equality and every relation atom that has a variable of ys as an argument
    replaced by 'false', and likewise every negated subformula that contains such a relation
    atom, so that the variables of ys occur only in type literals.  ys are free variables of f."""
    k = f[0]
    if k == 'eq': return BOT if (f[1] in ys or f[2] in ys) else f
    if k == 'rel': return BOT if any(a in ys for a in f[2]) else f
    if k == 'not': return BOT if in_relation_atom(f[1], ys) else f
    if k == 'and': return conj(only_typed(f[1], ys), only_typed(f[2], ys))
    if k == 'or': return disj(only_typed(f[1], ys), only_typed(f[2], ys))
    if k in ('ex', 'all'):
        inner = only_typed(f[2], ys - {f[1]})
        return exists([f[1]], inner) if k == 'ex' else forall([f[1]], inner)
    if k == 'def': return define(((f[1], f[2], f[3]),), only_typed(f[4], ys))
    if k == 'defs': return define(f[1], only_typed(f[2], ys))
    return f

def in_relation_atom(f, ys):
    """Some variable of ys is, as a free variable of f, an argument of a relation atom of f."""
    k = f[0]
    if k == 'rel': return any(a in ys for a in f[2])
    if k in ('and', 'or'): return in_relation_atom(f[1], ys) or in_relation_atom(f[2], ys)
    if k in ('ex', 'all'): return in_relation_atom(f[2], ys - {f[1]})
    if k == 'not': return in_relation_atom(f[1], ys)
    if k == 'def': return in_relation_atom(f[4], ys)
    if k == 'defs': return in_relation_atom(f[2], ys)
    return False

# ---------- the calculus ----------

WITNESS = True          # apply the witness rule (W); the calculus is sound without it

def upper(f, S, V=None):
    """The upper type U_V(f), for all free variables of f if V is not given: a type formula over
    the variables in V that the closure 'exists (the other free variables of f). f' implies in
    every database that satisfies the schema."""
    return bound('U', f, fv(f) if V is None else V, S, {}, {})

def lower(f, V, S):
    """The lower type L_V(f): a type formula over the variables in V that implies the closure
    'exists (the other free variables of f). f' in every database that satisfies the schema."""
    return bound('L', f, V, S, {}, {})

def bound(side, f, V, S, ren, memo):
    """The upper type (side 'U') or the lower type (side 'L') of f for the index (V, ren).  The
    renaming ren, a dict from variables to variables, records the equalities that have been
    solved; f with its free variables renamed by ren is the instance of f.  V is the set of
    visible variables; the other free variables of the instance are hidden.  The result bounds
    the closure of the instance over its hidden variables, from above or from below.  f itself
    is never rewritten.  memo holds the types found so far; the recursive calls share it,
    because the witness rule asks for the same conjunctions again and again."""
    ren = {v: ren.get(v, v) for v in fv(f)}
    V = frozenset(V) & frozenset(ren.values())
    key = (side, f, V, tuple(sorted((v, w) for v, w in ren.items() if v != w)))
    if key not in memo: memo[key] = bound_rules(side, f, V, S, ren, memo)
    return memo[key]

def solve(cs, V, ren):
    """The solving step of (T6): removes the equalities among the conjuncts cs of which a side
    is hidden.  Returns the conjuncts that are left and the renaming, in which a hidden side of
    every such equality (the right side, if both are hidden) and all variables that were renamed
    to it are now renamed to the other side."""
    ren = dict(ren); left = []
    for c in cs:
        if c[0] != 'eq': left.append(c); continue
        x, y = ren.get(c[1], c[1]), ren.get(c[2], c[2])
        if x in V and y in V: left.append(c); continue
        if y in V: x, y = y, x                                   # now y is hidden
        for v, w in list(ren.items()):
            if w == y: ren[v] = x
        ren[y] = x
    return left, ren

def bound_rules(side, f, V, S, ren, memo):
    """The rules (T1) to (T8) and (W).  The upper relation of r is named (r, 'U'); its lower
    relation for the columns W, a tuple of positions counted from 0, is named (r, W)."""
    k = f[0]; inst = lambda x: ren.get(x, x)
    if k in ('true', 'false'): return f
    if k == 'lit':                                                                 # (T1)
        g = ('lit', inst(f[1]), f[2])
        return g if g[1] in V else exists([g[1]], g)
    if k == 'eq':                                                                  # (T2)
        x, y = inst(f[1]), inst(f[2])
        return ('eq', x, y) if (x in V and y in V and x != y) else TOP
    if k in ('ext', 'rel'):                                                        # (T3)
        args = tuple(inst(x) for x in arguments(f))    # in the instance, arguments may coincide
        if side == 'U':
            atom = (('rel', (f[1], 'U'), args) if k == 'rel'
                    else conj_all(('lit', x, S[f[1]][i]) for i, x in enumerate(args)))
            return exists(set(args) - V, atom)
        W = tuple(i for i, x in enumerate(args) if x in V or args.count(x) > 1)     # the fixed columns
        tied = {args[i] for i in W} - V                # hidden variables that stand in two columns
        if k == 'rel': return exists(tied, ('rel', (f[1], W), tuple(args[i] for i in W)))
        if len(W) >= 2: return BOT
        if len(W) == 1: return ('lit', args[W[0]], S[f[1]][W[0]])
        z = f"_{next(_fresh)}"
        return ('ex', z, ('lit', z, S[f[1]][0]))
    if k == 'or': return disj(bound(side, f[1], V, S, ren, memo), bound(side, f[2], V, S, ren, memo))  # (T4)
    if k == 'ex': return bound(side, f[2], V, S, ren, memo)                        # (T5)
    if k == 'and':                                                                 # (T6)
        cs, ren = solve(conjuncts(f), V, ren)
        if len(cs) < 2: return bound(side, conj_all(cs), V, S, ren, memo)
        seen = {}
        for c in cs:
            for v in {ren.get(v, v) for v in fv(c)} - V: seen[v] = seen.get(v, 0) + 1
        Z = {v for v, cnt in seen.items() if cnt > 1}
        res = exists(Z, conj_all(bound(side, c, V | Z, S, ren, memo) for c in cs))
        for i, c in enumerate(cs if (WITNESS and side == 'L') else ()):            # (W)
            if c[0] != 'ext': continue
            args = tuple(ren.get(x, x) for x in arguments(c)); types = S[c[1]]
            if len(set(args)) < len(args): continue
            rest = conj_all(cs[:i] + cs[i + 1:])
            for j, x in enumerate(args):
                if any(y in V for y in args if y != x): continue
                Y = [y for y in args if y != x]
                body = only_typed(bound('L', rest, V | set(args), S, ren, memo), set(Y))
                if body == BOT: continue                 # the term would contradict the schema
                for l, y in enumerate(args):
                    if y != x: body = disj(('lit', y, ttc.W.neg(types[l])), body)
                term = conj(('lit', x, types[j]), forall(Y, body))
                res = disj(res, term if x in V else exists([x], term))
        return res
    if k == 'not':                                                                 # (T7)
        A = frozenset(inst(v) for v in fv(f[1]))
        if side == 'U': inner = replace_eq(bound('L', f[1], A, S, ren, memo), BOT)
        else: inner = replace_eq(bound('U', f[1], A, S, ren, memo), TOP)
        return exists(A - V, neg(inner))
    if k == 'def':                                                                 # (T8)
        r, params, body, rest = f[1:]
        if side == 'U':
            table = [((r, 'U'), params, bound('U', body, set(params), S, {}, memo))]
        else:
            table = [((r, W), tuple(params[i] for i in W), bound('L', body, {params[i] for i in W}, S, {}, memo))
                     for size in range(len(params) + 1) for W in itertools.combinations(range(len(params)), size)]
        return define(table, bound(side, rest, V, S, ren, memo))
    raise ValueError(k)

# ---------- evaluation in a concrete database ----------

def holds(f, db, s, rho=None):
    """Truth of the program or type formula f in the database db under the assignment s (a dict
    from variables to elements), with the relation variables denoting the sets in the dict rho.
    Definitions are least fixpoints, computed by iteration from the empty relations."""
    atoms, rels = db[0], db[1]; k = f[0]; D = range(len(atoms))
    if k == 'true': return True
    if k == 'false': return False
    if k == 'lit': return bool((f[2] >> atoms[s[f[1]]]) & 1)
    if k == 'eq': return s[f[1]] == s[f[2]]
    if k == 'ext': return tuple(s[x] for x in f[2]) in rels[f[1]]
    if k == 'rel': return tuple(s[x] for x in f[2]) in rho[f[1]]
    if k == 'and': return holds(f[1], db, s, rho) and holds(f[2], db, s, rho)
    if k == 'or': return holds(f[1], db, s, rho) or holds(f[2], db, s, rho)
    if k == 'not': return not holds(f[1], db, s, rho)
    if k == 'ex': return any(holds(f[2], db, {**s, f[1]: d}, rho) for d in D)
    if k == 'all': return all(holds(f[2], db, {**s, f[1]: d}, rho) for d in D)
    if k == 'def': return holds(f[4], db, s, fixpoint(((f[1], f[2], f[3]),), db, rho))
    if k == 'defs': return holds(f[2], db, s, fixpoint(f[1], db, rho))
    raise ValueError(k)

def fixpoint(table, db, rho):
    """rho extended by the simultaneous least fixpoint of the definitions in table."""
    key = (table, tuple(sorted((rho or {}).items(), key=repr)))
    if key in db[2]: return db[2][key]
    D = range(len(db[0])); cur = dict(rho or {})
    for name, params, body in table: cur[name] = frozenset()
    while True:
        new = dict(cur)
        for name, params, body in table:
            new[name] = frozenset(t for t in itertools.product(D, repeat=len(params))
                                  if holds(body, db, dict(zip(params, t)), cur))
        if new == cur: break
        cur = new
    db[2][key] = cur
    return cur

def projection_holds(f, V, db, s):
    """Truth of 'exists (the free variables of f outside V). f' under the assignment s of V."""
    hidden = sorted(fv(f) - set(V)); D = range(len(db[0]))
    return any(holds(f, db, {**s, **dict(zip(hidden, t))}) for t in itertools.product(D, repeat=len(hidden)))

def abstract(db, s, variables):
    """The abstract model of the assignment s on the given variables: the atoms of their values,
    which of them are equal, and the set of inhabited atoms."""
    atoms = db[0]
    return (tuple(atoms[s[v]] for v in variables),
            tuple(min(j for j, w in enumerate(variables) if s[w] == s[v]) for v in variables),
            frozenset(atoms))

# ---------- random databases that satisfy the schema ----------

def random_database(rnd, S, max_atoms=4, max_copies=3, inhabited=None):
    """A random database for the current world that satisfies the schema S exactly, or None if
    the chosen atoms admit none (the column types of an extensional must be all empty or all
    inhabited).  The inhabited atoms are those in `inhabited` if it is given, and random
    otherwise; every one of them gets between one and max_copies elements."""
    W = ttc.W
    chosen = inhabited if inhabited is not None else rnd.sample(range(W.m), rnd.randrange(1, min(max_atoms, W.m) + 1))
    atoms = [a for a in chosen for _ in range(rnd.randrange(1, max_copies + 1))]
    rels = {}
    for e, types in S.items():
        cols = [[d for d in range(len(atoms)) if (t >> atoms[d]) & 1] for t in types]
        if any(cols) and not all(cols): return None
        mode = rnd.randrange(3); r = set()
        if all(cols):
            if mode == 0: r = set(itertools.product(*cols))                 # the product of the column types
            if mode == 2:
                for t in itertools.product(*cols):
                    if rnd.random() < 0.3: r.add(t)
            for i, col in enumerate(cols):                                   # every column exactly its type
                for d in col:
                    if not any(t[i] == d for t in r):
                        r.add(tuple(d if j == i else rnd.choice(c) for j, c in enumerate(cols)))
        rels[e] = r
    return atoms, rels, {}

def satisfies_schema(db, S):
    atoms, rels = db[0], db[1]
    return all({t[i] for t in rels[e]} == {d for d in range(len(atoms)) if (ty >> atoms[d]) & 1}
               for e, types in S.items() for i, ty in enumerate(types))

# ---------- type formulas as type programs of the second addendum ----------

def schema_formula(S):
    """Sigma_S of the second addendum: the column types of each extensional are all empty or
    all inhabited.  This is all that the exact-fit schema implies about the type symbols."""
    res = TOP
    for e in sorted(S):
        empty = conj_all(('all', '_s', ('lit', '_s', ttc.W.neg(t))) for t in S[e])
        inhabited = conj_all(('ex', '_s', ('lit', '_s', t)) for t in S[e])
        res = conj(res, disj(empty, inhabited))
    return res

def variables(f):
    """All element variables of f, free or bound."""
    k = f[0]
    if k in ('true', 'false'): return set()
    if k == 'lit': return {f[1]}
    if k == 'eq': return {f[1], f[2]}
    if k in ('ext', 'rel'): return set(f[2])
    if k in ('and', 'or'): return variables(f[1]) | variables(f[2])
    if k in ('ex', 'all'): return {f[1]} | variables(f[2])
    if k == 'not': return variables(f[1])
    if k == 'def': return set(f[2]) | variables(f[3]) | variables(f[4])
    if k == 'defs': return set().union(*[set(ps) | variables(b) for _, ps, b in f[1]]) | variables(f[2])
    raise ValueError(k)

def at_atom(f, y, beta):
    """f with every type literal of y replaced by its truth value at the atom beta."""
    k = f[0]
    if k == 'lit': return (TOP if (f[2] >> beta) & 1 else BOT) if f[1] == y else f
    if k == 'and': return conj(at_atom(f[1], y, beta), at_atom(f[2], y, beta))
    if k == 'or': return disj(at_atom(f[1], y, beta), at_atom(f[2], y, beta))
    if k == 'not': return neg(at_atom(f[1], y, beta))
    if k in ('ex', 'all') and f[1] == y: return f                # another variable of this name
    if k == 'ex': return exists([f[1]], at_atom(f[2], y, beta))
    if k == 'all': return forall([f[1]], at_atom(f[2], y, beta))
    if k == 'def': return ('def', f[1], f[2], f[3], at_atom(f[4], y, beta))
    if k == 'defs': return ('defs', f[1], at_atom(f[2], y, beta))
    return f

def to_type_program(f, col):
    """The type formula f as a program of type_programs.py over the columns col[variable].
    'all' is expanded by Lemma 2 of the second addendum.  One relation variable can be in scope
    at a time, so simultaneous definitions are not supported."""
    W = ttc.W; k = f[0]
    if k == 'true': return ('all', W.top)
    if k == 'false': return ('all', 0)
    if k == 'lit': return ('lit', col[f[1]], f[2])
    if k == 'eq': return ('eq', col[f[1]], col[f[2]])
    if k in ('and', 'or'): return (k, to_type_program(f[1], col), to_type_program(f[2], col))
    if k == 'ex': return ('ex', col[f[1]], to_type_program(f[2], col))
    if k == 'not': return ('not', to_type_program(f[1], col))
    if k == 'all':
        y, body = f[1], f[2]
        if body[0] == 'lit' and body[1] == y: return ('all', body[2])          # an emptiness atom
        res = TOP
        for beta in range(W.m):
            res = conj(res, disj(('all', y, ('lit', y, W.neg(1 << beta))), at_atom(body, y, beta)))
        return to_type_program(res, col)
    if k == 'rel': return ('rel', tuple(col[x] for x in f[2]))
    if k == 'def': return ('def', tuple(col[x] for x in f[2]), to_type_program(f[3], col), to_type_program(f[4], col))
    raise ValueError(k)

def typing_of(f, free):
    """The saturated typing of the type formula f over the variables `free`, in this order,
    computed with the algorithm of the second addendum."""
    from type_programs import typing
    from bounded import bsaturate
    from bounded_typing_ops import bproj
    names = list(free) + sorted(variables(f) - set(free))
    col = {x: i for i, x in enumerate(names)}
    T = typing(to_type_program(f, col), len(names))
    return bsaturate(bproj(T, list(range(len(free))), len(names)))[0]

def entails(f, g, free, S):
    """Schema, hierarchy, f |= g for type formulas f and g: by Proposition 1 and Theorem 4 of
    the second addendum, the typing of (f and Sigma_S) lies below the typing of g."""
    from bounded import btleq
    return btleq(typing_of(conj(f, schema_formula(S)), free), typing_of(g, free))

# ---------- printing ----------

def show(f, nm):
    """The formula f as text.  nm maps propositions to short formulas, as pretty.namer() returns."""
    def rel_name(r):
        if isinstance(r, str): return r
        return f"{r[0]}^U" if r[1] == 'U' else f"{r[0]}^{{{','.join(str(i + 1) for i in r[1])}}}"
    def wrap(g, kinds): return '(' + show(g, nm) + ')' if g[0] in kinds else show(g, nm)
    k = f[0]
    if k == 'true': return 'true'
    if k == 'false': return 'false'
    if k == 'lit':
        t = nm.get(f[2], bin(f[2]))
        return f"{t}({f[1]})" if t.replace('~', '').isalnum() else f"({t})({f[1]})"
    if k == 'eq': return f"{f[1]} = {f[2]}"
    if k == 'ext': return f"{f[1]}({', '.join(f[2])})"
    if k == 'rel': return f"{rel_name(f[1])}({', '.join(f[2])})"
    if k == 'and': return ' & '.join(wrap(c, ('or', 'ex', 'all', 'def', 'defs')) for c in conjuncts(f))
    if k == 'or':
        parts = []; g = f
        while g[0] == 'or': parts.append(g[1]); g = g[2]
        parts.append(g)
        return ' | '.join(wrap(c, ('and', 'ex', 'all', 'def', 'defs')) for c in parts)
    if k == 'not': return '~' + wrap(f[1], ('and', 'or', 'ex', 'all', 'eq', 'def', 'defs'))
    if k in ('ex', 'all'):
        q = k; vs = []; g = f
        while g[0] == q: vs.append(g[1]); g = g[2]
        return f"{q} {','.join(vs)}. {wrap(g, ('and', 'or'))}"
    if k == 'def': return f"[{rel_name(f[1])}({', '.join(f[2])}) == {show(f[3], nm)}] {wrap(f[4], ('and', 'or'))}"
    if k == 'defs':
        ds = '; '.join(f"{rel_name(nme)}({', '.join(ps)}) == {show(b, nm)}" for nme, ps, b in f[1])
        return f"[{ds}] {wrap(f[2], ('and', 'or'))}"
    raise ValueError(k)

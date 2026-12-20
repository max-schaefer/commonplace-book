"""Section 4 of the second addendum, end to end, on random flat type programs with emptiness
atoms and negation; and Lemma 2 on random formulas.

(1) For each program, the typing that type_programs.typing computes must have exactly the
    abstract models in which the program is true.  Truth is evaluated directly, in every
    interpretation with at most n elements per atom and under every assignment of its n
    columns.  The same run checks that truth depends only on the abstract model (Lemmas 1
    and 10).
(2) Lemma 2: if y occurs only in type literals, then  all y. phi  is equivalent to the
    conjunction over the atoms beta of  (all ~beta) or phi_beta.

Expected: (1) 4,500 programs in five runs, 2,375 of them with negation and 2,160 with emptiness
atoms; truth is always determined by the abstract model and no typing has wrong models.
(2) 2,800 formulas in three runs, the two sides never differ.
"""
import itertools, random, time
import bounded, ttc
from bounded import *
from type_programs import typing, holds, count

def gen(rnd, depth, eqfree, scope, n, counter):
    """A random flat program.  scope: the columns of the variables that may occur free;
    counter[0]: the next unused column, for the next bound variable."""
    W = ttc.W
    leaf = depth == 0 or rnd.random() < 0.25
    if leaf:
        k = rnd.random()
        if k < 0.25: return ('all', rnd.randrange(0, W.top + 1))
        if k < 0.45 and not eqfree and len(scope) >= 2:
            i, j = rnd.sample(scope, 2); return ('eq', i, j)
        return ('lit', rnd.choice(scope), rnd.randrange(0, W.top + 1))
    k = rnd.random()
    if k < 0.3: return ('and', gen(rnd, depth - 1, eqfree, scope, n, counter), gen(rnd, depth - 1, eqfree, scope, n, counter))
    if k < 0.55: return ('or', gen(rnd, depth - 1, eqfree, scope, n, counter), gen(rnd, depth - 1, eqfree, scope, n, counter))
    if k < 0.8 and counter[0] < n:
        y = counter[0]; counter[0] += 1
        return ('ex', y, gen(rnd, depth - 1, eqfree, scope + [y], n, counter))
    return ('not', gen(rnd, depth - 1, True, scope, n, counter))

def run(syms, h, n, nfree, trials, depth, seed):
    ttc.W = World(syms, h) if h else World(syms); W = ttc.W
    rnd = random.Random(seed)
    models = all_models(n); index = {m: k for k, m in enumerate(models)}
    # every interpretation with at most n elements per atom, and every assignment of the n columns
    worlds = []
    for mult in itertools.product(range(n + 1), repeat=W.m):
        if sum(mult) == 0: continue
        atoms = [x for x in range(W.m) for _ in range(mult[x])]
        A = 0
        for x in atoms: A |= 1 << x
        for sigma in itertools.product(range(len(atoms)), repeat=n):
            alpha = tuple(atoms[d] for d in sigma)
            first = {}
            e = tuple(first.setdefault(sigma[i], i) for i in range(n))
            worlds.append((atoms, sigma, index[(alpha, e, A)]))
    assert {k for _, _, k in worlds} == set(range(len(models)))        # every abstract model is realised
    bad = illdef = nots = alls = 0; t0 = time.time()
    for _ in range(trials):
        f = gen(rnd, depth, False, list(range(nfree)), n, [nfree])
        nots += count(f, 'not') > 0; alls += count(f, 'all') > 0
        true = false = 0
        for atoms, sigma, k in worlds:
            if holds(f, atoms, sigma): true |= 1 << k
            else: false |= 1 << k
        if true & false: illdef += 1
        if models_of(typing(f, n), models) != true: bad += 1
    print(f"atoms={W.m} columns={n} free variables={nfree}: {trials} programs ({nots} with negation, {alls} with emptiness atoms), "
          f"abstract models {len(models)}, interpretations with assignment {len(worlds)}: "
          f"truth not determined by the abstract model {illdef}, typing with wrong models {bad} ({time.time()-t0:.0f}s)", flush=True)

def gen_y(rnd, depth, eqfree, scope, y, n, counter):
    """Like gen, but y may occur, and only as the argument of type literals."""
    W = ttc.W
    if depth == 0 or rnd.random() < 0.25:
        k = rnd.random()
        if k < 0.15: return ('all', rnd.randrange(0, W.top + 1))
        if k < 0.3 and not eqfree and len(scope) >= 2:
            i, j = rnd.sample(scope, 2); return ('eq', i, j)
        return ('lit', rnd.choice(scope + [y, y]), rnd.randrange(0, W.top + 1))
    k = rnd.random()
    if k < 0.3: return ('and', gen_y(rnd, depth - 1, eqfree, scope, y, n, counter), gen_y(rnd, depth - 1, eqfree, scope, y, n, counter))
    if k < 0.55: return ('or', gen_y(rnd, depth - 1, eqfree, scope, y, n, counter), gen_y(rnd, depth - 1, eqfree, scope, y, n, counter))
    if k < 0.8 and counter[0] < n:
        z = counter[0]; counter[0] += 1
        return ('ex', z, gen_y(rnd, depth - 1, eqfree, scope + [z], y, n, counter))
    return ('not', gen_y(rnd, depth - 1, True, scope, y, n, counter))

def subst(f, y, beta):
    """f with every literal t(x_y) replaced by its truth value at the atom beta."""
    op = f[0]
    if op == 'lit' and f[1] == y: return ('all', ttc.W.top if f[2] & beta else 0)   # true / false
    if op in ('lit', 'eq', 'all'): return f
    if op == 'ex': return ('ex', f[1], subst(f[2], y, beta))
    if op == 'not': return ('not', subst(f[1], y, beta))
    return (op, subst(f[1], y, beta), subst(f[2], y, beta))

def run2(syms, h, n, trials, depth, seed):
    ttc.W = World(syms, h) if h else World(syms); W = ttc.W
    rnd = random.Random(seed); y = 1
    worlds = []
    for mult in itertools.product(range(3), repeat=W.m):
        if sum(mult) == 0: continue
        atoms = [x for x in range(W.m) for _ in range(mult[x])]
        for sigma in itertools.product(range(len(atoms)), repeat=n): worlds.append((atoms, sigma))
    bad = 0
    for _ in range(trials):
        f = gen_y(rnd, depth, False, [0], y, n, [2])
        for atoms, sigma in worlds:
            s = list(sigma); lhs = True
            for d in range(len(atoms)):
                s[y] = d
                if not holds(f, atoms, s): lhs = False; break
            rhs = all(holds(('or', ('all', W.top & ~beta), subst(f, y, beta)), atoms, sigma) for beta in atoms_of(W.top))
            if lhs != rhs: bad += 1; break
    print(f"Lemma 2: atoms={W.m} columns={n}: {trials} formulas, {len(worlds)} interpretations with assignment each: "
          f"formulas on which the two sides differ {bad}", flush=True)

if __name__ == "__main__":
    run(['a'], None, 2, 1, 1500, 3, 1)
    run(['a'], None, 3, 1, 1000, 4, 2)
    run(['a', 'b'], lambda v: not (v['a'] and v['b']), 2, 1, 1200, 3, 3)
    run(['a', 'b'], lambda v: not (v['a'] and v['b']), 3, 2, 400, 4, 4)
    run(['a', 'b'], None, 2, 1, 400, 3, 5)
    run2(['a'], None, 3, 1500, 4, 11)
    run2(['a', 'b'], lambda v: not (v['a'] and v['b']), 3, 1000, 4, 12)
    run2(['a', 'b'], None, 3, 300, 3, 13)

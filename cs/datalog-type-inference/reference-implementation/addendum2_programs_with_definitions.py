"""Section 4 of the second addendum, end to end, on random type programs with a definition.

Each program is  [ r(x_params) == body ] rest  with a relation r of arity 1 or 2, emptiness
atoms and negation; r may occur in its own body.  The typing that type_programs.typing
computes, with the fixpoint loop of Algorithm 3, must have exactly the abstract models in which
the program is true.  Truth is evaluated directly, as a least fixpoint, in two interpretations
for each abstract model, which also checks that it depends only on the abstract model.

Expected: 1,570 programs in four runs, 750 of them recursive, 1,073 with negation and 1,115
with emptiness atoms; truth is always determined by the abstract model and no typing has wrong
models.  The loop for the definition runs at most three times.
"""
import itertools, random, time
import bounded, ttc
from bounded import *
from type_programs import typing, holds, realise, count

def gen(rnd, depth, eqfree, scope, n, counter, arity, rel_ok):
    """A random formula.  scope: the columns of the variables that may occur free; counter[0]:
    the next unused column; arity: that of the defined relation; rel_ok: it may occur."""
    W = ttc.W
    if depth == 0 or rnd.random() < 0.22:
        k = rnd.random()
        if rel_ok and k < 0.4: return ('rel', tuple(rnd.choice(scope) for _ in range(arity)))
        if k < 0.55: return ('all', rnd.randrange(0, W.top + 1))
        if k < 0.7 and not eqfree and len(scope) >= 2:
            i, j = rnd.sample(scope, 2); return ('eq', i, j)
        return ('lit', rnd.choice(scope), rnd.randrange(1, W.top + 1))
    k = rnd.random()
    if k < 0.3: return ('and', gen(rnd, depth - 1, eqfree, scope, n, counter, arity, rel_ok),
                        gen(rnd, depth - 1, eqfree, scope, n, counter, arity, rel_ok))
    if k < 0.6: return ('or', gen(rnd, depth - 1, eqfree, scope, n, counter, arity, rel_ok),
                        gen(rnd, depth - 1, eqfree, scope, n, counter, arity, rel_ok))
    if k < 0.85 and counter[0] < n:
        y = counter[0]; counter[0] += 1
        return ('ex', y, gen(rnd, depth - 1, eqfree, scope + [y], n, counter, arity, rel_ok))
    # a negated subformula: no equality and no free relation variable
    return ('not', gen(rnd, depth - 1, True, scope, n, counter, arity, False))

def run(syms, h, n, arity, trials, depth, seed):
    ttc.W = World(syms, h) if h else World(syms); W = ttc.W
    rnd = random.Random(seed)
    models = all_models(n)
    worlds = [(realise(alpha, e, A, 0), realise(alpha, e, A, 2)) for (alpha, e, A) in models]
    bad = illdef = recursive = withnot = withall = 0
    stats = {'iterations': 0, 'bounded': 0}; t0 = time.time()
    for _ in range(trials):
        params = tuple(range(1, 1 + arity)); counter = [1 + arity]
        body = gen(rnd, depth, False, list(params), n, counter, arity, True)
        rest = gen(rnd, depth - 1, False, [0], n, counter, arity, True)
        f = ('def', params, body, rest)
        recursive += count(body, 'rel') > 0; withnot += count(f, 'not') > 0; withall += count(f, 'all') > 0
        got = models_of(typing(f, n, None, stats), models)
        for k, ((at1, s1), (at2, s2)) in enumerate(worlds):
            v1 = holds(f, at1, s1); v2 = holds(f, at2, s2)
            if v1 != v2: illdef += 1
            if v1 != bool((got >> k) & 1): bad += 1; break
    print(f"atoms={W.m} columns={n} definition of arity {arity}: {trials} programs ({recursive} recursive, {withnot} with negation, "
          f"{withall} with emptiness atoms, {stats['bounded']} whose defined relation has a typing with bounds), "
          f"at most {stats['iterations']} iterations of the loop: truth not determined by the abstract model {illdef}, "
          f"typing with wrong models {bad} ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    run(['a'], None, 3, 1, 700, 3, 21)
    run(['a'], None, 4, 2, 250, 3, 22)
    run(['a', 'b'], lambda v: not (v['a'] and v['b']), 3, 1, 500, 3, 23)
    run(['a', 'b'], lambda v: not (v['a'] and v['b']), 4, 2, 120, 3, 24)

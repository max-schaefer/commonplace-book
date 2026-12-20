"""Type programs with emptiness atoms and negation: the typing algorithm of Section 4 of the
second addendum, and direct evaluation in a concrete interpretation.

A program over the columns 0, ..., n-1 is a nested tuple:

    ('lit', i, t)                  the type proposition t holds of x_i
    ('eq', i, j)                   x_i = x_j
    ('all', t)                     emptiness atom: every individual satisfies t
    ('and', f, g)   ('or', f, g)
    ('ex', y, f)                   exists x_y. f
    ('not', f)                     f without 'eq' and without free relation variable
    ('rel', args)                  the defined relation applied to the columns args
    ('def', params, body, rest)    [ r(x_params) == body ] rest

Every element variable, free or bound, has a column of its own, as Algorithm 3 of the first
addendum assumes.  One relation variable is in scope at a time: a definition inside the scope
of another one hides it.  That is all the checks need.
"""
import itertools
import ttc
from bounded import bsaturate
from bounded_typing_ops import (binst, bforget, bproj, btmeet, btjoin, blit, beq, ball, bcompl,
                                identity_part)

def typing(f, n, eta=None, stats=None):
    """Typing(f, eta): the saturated n-ary typing of f, with the relation variable in scope
    typed by eta.  This is Algorithm 3 of the first addendum on bounded typings, with the two
    cases that the second addendum adds, for emptiness atoms and for negation.  If stats is a
    dict, it records the largest number of iterations of the loop for a definition and counts
    the definitions whose typing has a bound."""
    op = f[0]
    if op == 'lit': return blit(n, f[1], f[2])
    if op == 'eq': return beq(n, f[1], f[2])
    if op == 'all': return ball(n, f[1])
    if op == 'rel': return bsaturate(binst(eta, list(f[1]), n))[0]
    if op == 'and': return bsaturate(btmeet(typing(f[1], n, eta, stats), typing(f[2], n, eta, stats)))[0]
    if op == 'or': return bsaturate(btjoin(typing(f[1], n, eta, stats), typing(f[2], n, eta, stats)))[0]
    if op == 'ex': return bsaturate(bforget(typing(f[2], n, eta, stats), f[1]))[0]
    if op == 'not': return bsaturate(bcompl(identity_part(typing(f[1], n, eta, stats)), n))[0]
    if op == 'def':
        params, body, rest = f[1], f[2], f[3]
        R = frozenset(); it = 0
        while True:
            Rn = bsaturate(bproj(typing(body, n, R, stats), list(params), n))[0]; it += 1
            if Rn == R: break
            R = Rn
        if stats is not None:
            stats['iterations'] = max(stats['iterations'], it)
            stats['bounded'] += any(t[3] != ttc.W.top for t in R)
        return typing(rest, n, R, stats)
    raise ValueError(op)

def holds(f, atoms, sigma, rho=None):
    """Truth of f in the interpretation whose elements 0, 1, ... have the atoms atoms[0],
    atoms[1], ... (indices of atoms of the current world), under the assignment sigma of
    elements to the columns and with the relation variable in scope denoting the set rho of
    tuples.  A definition is evaluated as a least fixpoint, by iteration from the empty
    relation."""
    op = f[0]
    if op == 'lit': return bool((f[2] >> atoms[sigma[f[1]]]) & 1)
    if op == 'eq': return sigma[f[1]] == sigma[f[2]]
    if op == 'all': return all((f[1] >> x) & 1 for x in atoms)
    if op == 'rel': return tuple(sigma[a] for a in f[1]) in rho
    if op == 'and': return holds(f[1], atoms, sigma, rho) and holds(f[2], atoms, sigma, rho)
    if op == 'or': return holds(f[1], atoms, sigma, rho) or holds(f[2], atoms, sigma, rho)
    if op == 'ex':
        s = list(sigma)
        for d in range(len(atoms)):
            s[f[1]] = d
            if holds(f[2], atoms, s, rho): return True
        return False
    if op == 'not': return not holds(f[1], atoms, sigma, rho)
    if op == 'def':
        params, body, rest = f[1], f[2], f[3]
        rel = set()
        while True:
            new = set()
            for tup in itertools.product(range(len(atoms)), repeat=len(params)):
                s = list(sigma)
                for c, d in zip(params, tup): s[c] = d
                if holds(body, atoms, s, rel): new.add(tup)
            if new == rel: break
            rel = new
        return holds(rest, atoms, sigma, rel)
    raise ValueError(op)

def realise(alpha, e, A, mult):
    """An interpretation and an assignment with the abstract model (alpha, e, A), with `mult`
    further elements for each atom of A.  Returns (atoms, sigma) as holds expects them."""
    W = ttc.W
    atoms = []; sigma = [None] * len(alpha)
    for i in range(len(alpha)):
        if e[i] == i:
            sigma[i] = len(atoms); atoms.append(alpha[i])
        else: sigma[i] = sigma[e[i]]
    for x in range(W.m):
        if (A >> x) & 1:
            need = mult if x in atoms else max(mult, 1)
            atoms.extend([x] * need)
    return atoms, sigma

def count(f, op):
    """The number of nodes of f with the operator op."""
    return (f[0] == op) + sum(count(g, op) for g in f[1:] if isinstance(g, tuple) and g and isinstance(g[0], str))

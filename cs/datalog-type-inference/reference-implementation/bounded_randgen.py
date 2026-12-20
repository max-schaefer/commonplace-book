"""Random bounded TTCs over the current world.  Uses the global `random`; each script that
draws from it seeds it first, so repeated runs print the same numbers."""
import random
import ttc
from bounded import bnorm, setparts

def rand_bttc(n, maxC=2, ident=False, pbound=0.6):
    """A random n-ary bounded TTC in normal form: with probability pbound a random bound and
    otherwise top, at most maxC constraints besides the column types, and the identity
    partition if ident is set."""
    W = ttc.W
    d = random.randrange(1, W.top + 1) if random.random() < pbound else W.top
    sub = [x for x in range(1, W.top + 1) if x & ~d == 0]
    part = tuple(range(n)) if ident else random.choice(list(setparts(n)))
    comps = [0] * n
    for r in sorted(set(part)):
        x = random.choice(sub)
        for i in range(n):
            if part[i] == r: comps[i] = x
    C = {random.choice(sub) for _ in range(random.randrange(0, maxC + 1))}
    return bnorm(tuple(comps), [(i, part[i]) for i in range(n)], C, d)

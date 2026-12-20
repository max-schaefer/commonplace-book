"""Random TTCs and typings over the current world.  Importing this module seeds `random`, so
the scripts that use it print the same numbers on every run."""
import ttc, random, itertools
from ttc import *

random.seed(1)

def rand_ttc(n, maxC=2):
    """A random n-ary TTC with at most maxC constraints besides its column types."""
    W = ttc.W
    part_choices = list(setparts(n))
    part = random.choice(part_choices)
    comps = [0] * n
    for r in sorted(set(part)):
        x = random.randrange(1, W.top + 1)
        for i in range(n):
            if part[i] == r: comps[i] = x
    C = {random.randrange(1, W.top + 1) for _ in range(random.randrange(0, maxC + 1))}
    return mk(comps, [(i, part[i]) for i in range(n)], C)

def rand_typing(n, k=2):
    """A random n-ary typing with at most k TTCs."""
    return maxbot({rand_ttc(n) for _ in range(random.randrange(1, k + 1))})

"""Searches random pairs of TTCs for instances where Algorithm 4 still loses a useful consensus
after the base case is corrected and rule 3 is removed, but no longer once l and r are
maintained over whole classes.  Prints the first three.  Atoms are printed as words, with a
capital letter for a type symbol that is false.
"""
import ttc, random
from ttc import *
from randgen import rand_ttc
from paper_algorithms import alg3, lost

def nm(x):
    W = ttc.W
    return '{' + ','.join(''.join(s if v else s.upper() for s, v in zip(W.syms, W.atoms[i])) for i in range(W.m) if (x >> i) & 1) + '}'
def show(t): return f"({', '.join(nm(c) for c in t[0])} | part={t[1]} | C={sorted(nm(c) for c in t[2])})"

ttc.W = World(['a', 'b'])
random.seed(9)
found = 0
for _ in range(200000):
    n = random.choice([2, 3])
    t1, t2 = rand_ttc(n, 0), rand_ttc(n, 0)
    L = lost(n, t1, t2, base_fix=True, rule3=False)
    if L and not lost(n, t1, t2, base_fix=True, rule3=False, lr_fix=True):
        print("n =", n); print(" t1 =", show(t1)); print(" t2 =", show(t2)); print(" lost J =", L)
        for J in L:
            print("   consensus:", show(consJ(t1, t2, frozenset(j - 1 for j in J))))
        found += 1
        if found == 3: break
print("found", found)

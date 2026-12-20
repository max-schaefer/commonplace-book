"""The reduction in the proof of Theorem 9 of the addendum (containment of type programs is
coNEXPTIME-hard), for kappa = 1, that is, the 2 x 2 grid.

Checks the successor formula for up to four bits.  Then, for 120 random tiling instances,
compares "theta1 does not entail theta2" with the existence of a tiling found by brute force.
The type programs are evaluated directly on every set of inhabited proper atoms.  This script
does not use the TTC machinery.  Expected: 120/120 instances agree.
"""
import itertools, random
random.seed(5)

def bits(v, K): return tuple((v >> i) & 1 for i in range(K))          # bit 0 = least significant
def succ_formula(x, y):   # x, y: bit tuples; the formula used in the reduction
    K = len(x)
    return any((not x[i]) and y[i] and all(x[j] and not y[j] for j in range(i)) and all(x[j] == y[j] for j in range(i + 1, K))
               for i in range(K))
for K in (1, 2, 3, 4):
    ok = all(succ_formula(bits(a, K), bits(b, K)) == (b == a + 1) for a in range(2 ** K) for b in range(2 ** K))
    print(f"successor formula correct for K={K}: {ok}")

def check(K, s, Hc, Vc, w, subsets):
    n = 2 ** K
    proper = [(i, j, th) for i in range(n) for j in range(n) for th in range(s)]
    def eqrow(x, y): return x[0] == y[0]
    def eqcol(x, y): return x[1] == y[1]
    def succrow(x, y): return succ_formula(bits(x[0], K), bits(y[0], K))
    def succcol(x, y): return succ_formula(bits(x[1], K), bits(y[1], K))
    def succcell(x, y): return (eqrow(x, y) and succcol(x, y)) or (succrow(x, y) and x[1] == n - 1 and y[1] == 0)
    def theta1(A):
        allp = {x for x in A if x[0] == n - 1 and x[1] == n - 1}
        while True:
            new = {x for x in A if x not in allp and any(succcell(x, y) for y in allp)}
            if not new: break
            allp |= new
        return any(x[0] == 0 and x[1] == 0 for x in allp)
    def theta2(A):
        for x in A:
            if x[0] == 0 and x[1] < len(w) and x[2] != w[x[1]]: return True
            for y in A:
                if eqrow(x, y) and eqcol(x, y) and x[2] != y[2]: return True
                if eqrow(x, y) and succcol(x, y) and (x[2], y[2]) not in Hc: return True
                if succrow(x, y) and eqcol(x, y) and (x[2], y[2]) not in Vc: return True
        return False
    def tiling_exists():
        for f in itertools.product(range(s), repeat=n * n):
            g = lambda i, j: f[i * n + j]
            if any(g(0, j) != w[j] for j in range(len(w))): continue
            if all((g(i, j), g(i, j + 1)) in Hc for i in range(n) for j in range(n - 1)) and \
               all((g(i, j), g(i + 1, j)) in Vc for i in range(n - 1) for j in range(n)): return True
        return False
    noncontained = any(theta1(A) and not theta2(A) for A in subsets(proper))
    return noncontained == tiling_exists()

def all_subsets(proper):
    for mask in range(1, 2 ** len(proper)):
        yield [x for i, x in enumerate(proper) if mask >> i & 1]
agree = tot = 0
for _ in range(120):
    s = random.choice([2, 3])
    pairs = [(a, b) for a in range(s) for b in range(s)]
    Hc = {pr for pr in pairs if random.random() < 0.6}; Vc = {pr for pr in pairs if random.random() < 0.6}
    w = [random.randrange(s)]
    tot += 1; agree += check(1, s, Hc, Vc, w, all_subsets)
print(f"tiling reduction, K=1 (2x2 grid), all sets of inhabited proper atoms: {agree}/{tot} instances agree")

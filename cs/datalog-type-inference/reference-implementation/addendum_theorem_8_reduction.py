"""The reduction in the proof of Theorem 8 of the addendum (containment of flat type programs is
Pi_2^p-hard), compared with a brute-force solver on 400 random formulas
"forall x1 x2 exists y1 y2. CNF".

The two type programs are closed, so they are evaluated directly on every set of inhabited
atoms.  This script does not use the TTC machinery.  Expected: 400/400 instances agree.
"""
import itertools, random
random.seed(2)
p, q = 2, 2
atoms = list(itertools.product([0, 1], repeat=1 + p))          # (t, a1, a2)
def theta1(A):
    return all(any(x[1 + i] for x in A) for i in range(p)) and any(x[0] for x in A) and any(not x[0] for x in A)
def theta2(A, clauses):
    for us in itertools.product(A, repeat=p):
        if not all(us[i][1 + i] for i in range(p)): continue
        for ys in itertools.product(A, repeat=q):
            val = lambda lit: (us[lit[1]][0] if lit[0] == 'x' else ys[lit[1]][0]) == lit[2]
            if all(any(val(l) for l in cl) for cl in clauses): return True
    return False
def qbf(clauses):
    for X in itertools.product([0, 1], repeat=p):
        ok = False
        for Y in itertools.product([0, 1], repeat=q):
            val = lambda lit: (X[lit[1]] if lit[0] == 'x' else Y[lit[1]]) == lit[2]
            if all(any(val(l) for l in cl) for cl in clauses): ok = True; break
        if not ok: return False
    return True
agree = tot = yes = 0
for _ in range(400):
    clauses = [[(random.choice('xy'), random.randrange(2), random.randrange(2)) for _ in range(3)] for _ in range(random.randrange(2, 7))]
    contained = True
    for r in range(1, len(atoms) + 1):
        for A in itertools.combinations(atoms, r):
            if theta1(A) and not theta2(A, clauses): contained = False; break
        if not contained: break
    truth = qbf(clauses)
    tot += 1; agree += contained == truth; yes += truth
print(f"Pi2 reduction: {agree}/{tot} random instances agree (true instances: {yes})")

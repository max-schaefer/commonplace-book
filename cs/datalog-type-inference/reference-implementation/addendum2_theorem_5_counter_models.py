"""The counter-model constructions in the proof of Theorem 5 of the second addendum, replayed
on random instances.  The complexity classes themselves rest on the proof.

(a) Typings: a model of a member of T1 that satisfies no member of T2 can be cut down to the
    atoms of the columns, one atom for each constraint, and one atom outside each bound of T2
    that the set of inhabited atoms violates.
(b) Flat programs with emptiness atoms: if theta1 does not entail theta2, there is a
    counter-model with at most one element for each free variable, each existential quantifier
    of theta1 and each emptiness atom of theta2.
(d) A closed program with emptiness atoms is satisfiable iff, for some set Z of its emptiness
    atoms, it holds in the interpretation with exactly one element for each atom that
    satisfies Z.

Expected: (a) 2,300 pairs of typings and 9,328 models, no reduced model wrong; (b) 1,100 pairs
of programs, 564 with a counter-model, none larger than the bound; (d) 2,000 programs, 1,516
satisfiable, the criterion never wrong.
"""
import itertools, random
import bounded, ttc
from bounded import *
from bounded_randgen import rand_bttc
from type_programs import holds, count

def lowest(x): return x & -x

def part_a(seed=5):
    random.seed(seed)
    pairs = models = bad = 0; biggest = 0
    for syms, h, trials in ((['a', 'b'], lambda v: not (v['a'] and v['b']), 1500), (['a', 'b'], None, 800)):
        ttc.W = World(syms, h) if h else World(syms)
        for _ in range(trials):
            n = random.choice([0, 1, 2])
            T1 = breduce({rand_bttc(n, pbound=0.7) for _ in range(random.randrange(1, 3))})
            T2 = breduce({rand_bttc(n, pbound=0.7) for _ in range(random.randrange(1, 4))})
            pairs += 1
            for (alpha, e, A) in all_models(n):
                if any(bsatisfies(t, alpha, e, A) for t in T2): continue
                for tau in T1:
                    if not bsatisfies(tau, alpha, e, A): continue
                    models += 1
                    comps, part, C, d = tau
                    A0 = 0
                    for x in alpha: A0 |= 1 << x
                    for c in C: A0 |= lowest(c & A)                      # one atom of A in each constraint
                    for t2 in T2:
                        if A & ~t2[3]: A0 |= lowest(A & ~t2[3])          # one atom of A outside the bound
                    biggest = max(biggest, bin(A0).count("1") - (n + len(C) + len(T2)))
                    if not bsatisfies(tau, alpha, part, A0) or any(bsatisfies(t, alpha, part, A0) for t in T2): bad += 1
    print(f"(a) {pairs} pairs of typings, {models} models of a member of T1 that violate T2: "
          f"reduced model wrong in {bad} cases; size never above n + |C| + |T2|: {biggest <= 0}")

def gen_pos(rnd, depth, scope, n, counter):
    """A random flat program with emptiness atoms and without negation."""
    W = ttc.W
    if depth == 0 or rnd.random() < 0.25:
        k = rnd.random()
        if k < 0.3: return ('all', rnd.randrange(0, W.top + 1))
        if k < 0.45 and len(scope) >= 2:
            i, j = rnd.sample(scope, 2); return ('eq', i, j)
        return ('lit', rnd.choice(scope), rnd.randrange(0, W.top + 1))
    k = rnd.random()
    if k < 0.35: return ('and', gen_pos(rnd, depth - 1, scope, n, counter), gen_pos(rnd, depth - 1, scope, n, counter))
    if k < 0.65: return ('or', gen_pos(rnd, depth - 1, scope, n, counter), gen_pos(rnd, depth - 1, scope, n, counter))
    if counter[0] < n:
        y = counter[0]; counter[0] += 1
        return ('ex', y, gen_pos(rnd, depth - 1, scope + [y], n, counter))
    return ('lit', rnd.choice(scope), rnd.randrange(0, W.top + 1))

def structures(maxmult):
    """Every interpretation with at most maxmult elements per atom, as a list of atom indices."""
    W = ttc.W
    for mult in itertools.product(range(maxmult + 1), repeat=W.m):
        if sum(mult): yield [x for x in range(W.m) for _ in range(mult[x])]

def part_b(seed=6):
    rnd = random.Random(seed)
    progs = failing = bad = 0
    for syms, h, trials in ((['a'], None, 600), (['a', 'b'], lambda v: not (v['a'] and v['b']), 500)):
        ttc.W = World(syms, h) if h else World(syms)
        structs = list(structures(3))            # column 0 is free; theta1 binds columns 1, 2 and theta2 columns 3, 4
        for _ in range(trials):
            f1 = gen_pos(rnd, 3, [0], 3, [1]); f2 = gen_pos(rnd, 3, [0], 5, [3])
            progs += 1
            bound = 1 + count(f1, 'ex') + count(f2, 'all')
            best = None
            for atoms in structs:
                for d in range(len(atoms)):
                    sigma = [d, 0, 0, 0, 0]
                    if holds(f1, atoms, sigma) and not holds(f2, atoms, sigma):
                        if best is None or len(atoms) < best: best = len(atoms)
            if best is not None:
                failing += 1
                if best > bound: bad += 1
    print(f"(b) {progs} pairs of flat programs with emptiness atoms, {failing} with a counter-model: "
          f"smallest counter-model larger than the bound of the proof in {bad} cases")

def emptiness_atoms(f):
    """The propositions t of the emptiness atoms ('all', t) of a flat program f."""
    if f[0] == 'all': return {f[1]}
    out = set()
    for g in f[1:]:
        if isinstance(g, tuple): out |= emptiness_atoms(g)
    return out

def part_d(seed=7):
    rnd = random.Random(seed)
    progs = sat = bad = 0
    for syms, h, trials in ((['a'], None, 800), (['a', 'b'], lambda v: not (v['a'] and v['b']), 800), (['a', 'b'], None, 400)):
        ttc.W = World(syms, h) if h else World(syms); W = ttc.W
        structs = list(structures(2))
        for _ in range(trials):
            f = ('ex', 0, gen_pos(rnd, 4, [0], 3, [1]))        # closed
            progs += 1
            brute = any(holds(f, atoms, [0, 0, 0]) for atoms in structs)
            crit = False
            ea = sorted(emptiness_atoms(f))
            for r in range(len(ea) + 1):
                for Z in itertools.combinations(ea, r):
                    AZ = W.top
                    for t in Z: AZ &= t
                    if AZ == 0: continue
                    atoms = [x for x in range(W.m) if (AZ >> x) & 1]
                    if holds(f, atoms, [0, 0, 0]): crit = True
            sat += brute
            if brute != crit: bad += 1
    print(f"(d) {progs} closed flat programs with emptiness atoms, {sat} satisfiable: criterion of the proof wrong in {bad} cases")

if __name__ == "__main__":
    part_a(); part_b(); part_d()

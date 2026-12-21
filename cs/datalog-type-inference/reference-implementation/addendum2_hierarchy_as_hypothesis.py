"""Section 8 of the second addendum: the hierarchy as a hypothesis.

A hierarchy H = forall x. h(x) is an emptiness atom.  The script compares three ways of taking
it into account: modulo H, as in Sections 1 to 7; in the free algebra over the same type
symbols, with the bound h pushed into every TTC first; and in the free algebra without the
hierarchy, cutting the saturated typing down to h at the end.

(1) Lemma 12 and Theorem 6 on random typings.  Saturating modulo H and saturating with the
    bound pushed in give the same typing, in the same number of rounds and with the same number
    of consensus TTCs built; cutting down the hierarchy-free saturation gives that typing too.
    Containment modulo H is decided alike by all three routes, also with the hierarchy on the
    left-hand side only.
(2) Lemma 12(b) for the operations of Section 2: the meet, forget, inst and proj give the same
    results on typings modulo H in both algebras.  Compl does not: it uses the top proposition
    and complements.  What the negation case returns modulo H is what it returns in the free
    algebra, cut down to h.
(3) Theorem 6 on random type programs with emptiness atoms and negation, the last two runs
    with a definition: the typing computed modulo H is the hierarchy-free typing cut down to h,
    and it is the typing of  (all h) and theta  in the free algebra.  Then, for two hierarchies
    h and h', the typing modulo 'h and h'' is the typing modulo h, cut down to h'.
(4) Lemma 13: the maximal non-degenerate meets of the members of two saturated typings form a
    saturated typing, also when one of the two typings is nullary.
(5) Proposition 3 on every typing of four small families: the bound of every implicant lies
    below the join D of the bounds of the members, the bound of every prime implicant contains
    the meet of those bounds, and the bounds of parts (b) and (c) hold.
(6) The program 'x and y lie in different atoms' of Proposition 2(a) of the addendum, for three
    type symbols and a hierarchy with four atoms.

Expected: (1) 2,420 pairs of typings in four runs, 968 of them containments, no disagreement;
(2) 1,200 instances of each operation, no disagreement, and 600 typings on none of which Compl
gives the same result in both algebras, while the saturated complements agree after cutting
down on all of them; (3) 1,260 programs in five runs, 260 of them with a definition, and 700
programs under two hierarchies, no disagreement; (4) 2,300 pairs of one arity and 1,548 pairs
with a nullary typing, the meet always saturated; (5) 4,018 typings, no violation; (6) 14
members modulo H, 254 without the hierarchy, and the 254 cut down to h are the 14.
"""
import itertools, random, time
import bounded, ttc
from bounded import *
from bounded_typing_ops import btmeet, bforget, binst, bproj, bcompl
from bounded_randgen import rand_bttc
from type_programs import typing, count
from addendum2_flat_programs import gen as gen_flat
from addendum2_programs_with_definitions import gen as gen_def

def maxb(S):
    """The maximal non-degenerate members of S; members of one shape are not merged."""
    S = [t for t in set(S) if not degenerate(t)]
    return frozenset(t for t in S if not any(u != t and bleq(t, u) for u in S))

class Setting:
    """The free algebra over the symbols syms, and the algebra modulo the hierarchy h."""
    def __init__(self, syms, h):
        self.free = World(syms); self.mod = World(syms, h)
        idx = {v: i for i, v in enumerate(self.free.atoms)}
        self.to_free = [idx[v] for v in self.mod.atoms]          # atom j modulo H is the free atom to_free[j]
        self.h = sum(1 << i for i in self.to_free)               # h as a proposition of the free algebra
    def down(self, x):
        """The proposition x of the free algebra, read modulo H."""
        return sum(1 << j for j, i in enumerate(self.to_free) if (x >> i) & 1)
    def up(self, x):
        """The proposition x modulo H, as its representative below h in the free algebra."""
        return sum(1 << i for j, i in enumerate(self.to_free) if (x >> j) & 1)
    def cut(self, T):
        """T cut down to h, in the free algebra: the meet of T with the typing of 'all h'."""
        return maxb({bnorm(t[0], ppairs(t), set(t[2]), t[3] & self.h) for t in T})
    def modulo(self, T):
        """The typing T of the free algebra, read modulo H.  The current world must be self.mod."""
        return breduce({bnorm(tuple(self.down(x) for x in t[0]), ppairs(t), {self.down(c) for c in t[2]}, self.down(t[3]))
                        for t in T})
    def as_free(self, T):
        """The typing T modulo H as a typing of the free algebra: the same TTCs, below the bound h."""
        return frozenset((tuple(self.up(x) for x in t[0]), t[1], frozenset(self.up(c) for c in t[2]), self.up(t[3])) for t in T)
    def fdown(self, f):
        """The program f, written with propositions of the free algebra, read modulo H."""
        op = f[0]
        if op == 'lit': return ('lit', f[1], self.down(f[2]))
        if op == 'all': return ('all', self.down(f[1]))
        if op in ('eq', 'rel'): return f
        if op == 'ex': return ('ex', f[1], self.fdown(f[2]))
        if op == 'not': return ('not', self.fdown(f[1]))
        if op == 'def': return ('def', f[1], self.fdown(f[2]), self.fdown(f[3]))
        return (op, self.fdown(f[1]), self.fdown(f[2]))

def typings(syms, h, arities, trials, seed, pbound):
    P = Setting(syms, h); random.seed(seed)
    same = cont_same = conts = 0; built = {'modulo H': 0, 'bound pushed in': 0, 'without the hierarchy': 0}; size_h = size_f = 0
    for _ in range(trials):
        n = random.choice(arities)
        ttc.W = P.free
        T1 = breduce({rand_bttc(n, pbound=pbound) for _ in range(random.randrange(1, 3))})
        T2 = breduce({rand_bttc(n, pbound=pbound) for _ in range(random.randrange(1, 4))})
        SF, _, bf = bsaturate(T2)                                # without the hierarchy
        SP, rp, bp = bsaturate(P.cut(T2))                        # the bound pushed in first
        left = P.cut(T1)
        ttc.W = P.mod
        SH, rh, bh = bsaturate(P.modulo(T2))                     # modulo H
        dec = btleq(P.modulo(T1), SH)
        ttc.W = P.free
        same += P.as_free(SH) == SP == P.cut(SF) and rh == rp and bh == bp
        cont_same += dec == btleq(left, SF) == btleq(left, SP)
        conts += dec
        built['modulo H'] += bh; built['bound pushed in'] += bp; built['without the hierarchy'] += bf
        size_h += len(SH); size_f += len(SF)
    print(f"  symbols {len(syms)}, atoms {P.mod.m} of {P.free.m}, arities {arities}: {trials} pairs of typings, {conts} containments; "
          f"same typing, rounds and consensus TTCs by all routes: {same}; same containment decisions: {cont_same}; "
          f"consensus TTCs built: " + ", ".join(f"{k} {v}" for k, v in built.items()) +
          f"; members of the saturated typings: modulo H {size_h}, without the hierarchy {size_f}", flush=True)

def operations(syms, h, n, trials, seed):
    P = Setting(syms, h); random.seed(seed); ok = {'meet': 0, 'forget': 0, 'inst': 0, 'proj': 0}
    for _ in range(trials):
        ttc.W = P.mod
        T = breduce({rand_bttc(n, pbound=0.3) for _ in range(random.randrange(1, 4))})
        G = breduce({rand_bttc(n, pbound=0.3) for _ in range(random.randrange(1, 4))})
        i = random.randrange(n); m = random.randrange(1, n + 1)
        R = breduce({rand_bttc(m, pbound=0.3) for _ in range(random.randrange(1, 3))})
        args = [random.randrange(n) for _ in range(m)]
        cols = random.sample(range(n), random.randrange(0, n + 1))
        mod = [btmeet(T, G), bforget(T, i), binst(R, args, n), bproj(T, cols, n)]
        ttc.W = P.free
        TF, GF, RF = P.as_free(T), P.as_free(G), P.as_free(R)
        free = [btmeet(TF, GF), bforget(TF, i), binst(RF, args, n), bproj(TF, cols, n)]
        for k, x, y in zip(ok, mod, free): ok[k] += P.as_free(x) == y
    print(f"  symbols {len(syms)}, atoms {P.mod.m} of {P.free.m}, arity {n}: {trials} instances of each operation; "
          f"same result in both algebras: " + ", ".join(f"{k} {v}" for k, v in ok.items()), flush=True)

def complement(syms, h, arities, trials, seed):
    P = Setting(syms, h); random.seed(seed); same = cut_same = 0
    for _ in range(trials):
        n = random.choice(arities)
        ttc.W = P.mod
        T = breduce({rand_bttc(n, ident=True, pbound=0.3) for _ in range(random.randrange(1, 3))})
        CH = bcompl(T, n); SH = bsaturate(CH)[0]
        ttc.W = P.free
        CF = bcompl(P.as_free(T), n)
        same += P.as_free(CH) == CF
        cut_same += P.as_free(SH) == P.cut(bsaturate(CF)[0])
    print(f"  symbols {len(syms)}, atoms {P.mod.m} of {P.free.m}, arities {arities}: {trials} typings; Compl gives the same result in "
          f"both algebras in {same}; the saturated complement in the free algebra, cut down to h, is the one modulo H in {cut_same}", flush=True)

def programs(syms, h, n, trials, depth, seed, arity=None):
    P = Setting(syms, h); rnd = random.Random(seed); same = withnot = withall = 0; t0 = time.time()
    for _ in range(trials):
        ttc.W = P.free
        if arity is None:
            f = gen_flat(rnd, depth, False, [0], n, [1])
        else:
            params = tuple(range(1, 1 + arity)); counter = [1 + arity]
            body = gen_def(rnd, depth, False, list(params), n, counter, arity, True)
            f = ('def', params, body, gen_def(rnd, depth - 1, False, [0], n, counter, arity, True))
        withnot += count(f, 'not') > 0; withall += count(f, 'all') > 0
        late = P.cut(typing(f, n))                               # the hierarchy-free typing, cut down to h
        hyp = typing(('and', ('all', P.h), f), n)                # the typing of (all h) and f
        ttc.W = P.mod
        TH = typing(P.fdown(f), n)                               # the typing modulo H
        same += P.as_free(TH) == late == hyp
    kind = "flat programs" if arity is None else f"programs with a definition of arity {arity}"
    print(f"  symbols {len(syms)}, atoms {P.mod.m} of {P.free.m}, columns {n}: {trials} {kind} ({withnot} with negation, "
          f"{withall} with emptiness atoms): the three typings agree in {same} ({time.time()-t0:.0f}s)", flush=True)

def strengthening(syms, h, h2, n, trials, depth, seed):
    P1 = Setting(syms, h); P2 = Setting(syms, h2); P12 = Setting(syms, lambda v: h(v) and h2(v))
    rnd = random.Random(seed); same = 0
    for _ in range(trials):
        ttc.W = P1.free
        f = gen_flat(rnd, depth, False, [0], n, [1])
        ttc.W = P1.mod; T1 = typing(P1.fdown(f), n)              # the typing modulo h
        ttc.W = P12.mod; T12 = typing(P12.fdown(f), n)           # the typing modulo 'h and h2'
        ttc.W = P1.free
        same += P2.cut(P1.as_free(T1)) == P12.as_free(T12)
    print(f"  symbols {len(syms)}, atoms {P1.mod.m} under h, {P2.mod.m} under h', {P12.mod.m} under both, columns {n}: "
          f"{trials} flat programs: the typing modulo h, cut down to h', is the typing modulo both in {same}", flush=True)

def meets(syms, h, arities, trials, seed):
    ttc.W = World(syms, h) if h else World(syms); random.seed(seed); ok = ok2 = mixed = mixed_ok = 0
    for _ in range(trials):
        n = random.choice(arities)
        T = breduce({rand_bttc(n) for _ in range(random.randrange(1, 4))})
        G = breduce({rand_bttc(n) for _ in range(random.randrange(1, 4))})
        ST, SG = bsaturate(T)[0], bsaturate(G)[0]
        M = maxb({bmeet(x, y) for x in ST for y in SG})          # no merging of members of one shape
        ok += bsaturate(M)[0] == M; ok2 += M == bsaturate(btmeet(T, G))[0]
        if n > 0:
            # a saturated nullary typing, read with n columns, and its meet with a saturated n-ary typing
            G0 = bsaturate(breduce({rand_bttc(0) for _ in range(random.randrange(1, 4))}))[0]
            lifted = frozenset(bnorm((g[3],) * n, [], set(g[2]), g[3]) for g in G0)
            M = maxb({bmeet(x, y) for x in lifted for y in ST})
            mixed += 1; mixed_ok += bsaturate(lifted)[0] == lifted and bsaturate(M)[0] == M
    print(f"  atoms {ttc.W.m}: {trials} pairs of typings of one arity: the meet of the saturations is saturated in {ok} "
          f"and is the saturation of the meet in {ok2}; {mixed} pairs of a nullary and another typing: saturated in {mixed_ok}", flush=True)

BELL = [1, 1, 2, 5]

def proposition_3(syms, h, n, k, trials):
    ttc.W = World(syms, h) if h else World(syms); top = ttc.W.top
    TT = all_bttcs(n); models = all_models(n); ms = {t: modelset(t, models) for t in TT}
    rnd = random.Random(5); typings_ = set()
    if trials is None:
        for j in range(1, k + 1):
            for comb in itertools.combinations(TT, j): typings_.add(maxb(comb))
    else:
        for _ in range(trials): typings_.add(maxb(rnd.sample(TT, k)))
    bad = {'a': 0, 'meet of the bounds': 0, 'b': 0, 'c': 0}
    for T in typings_:
        u = 0; D = 0; I = top
        for t in T: u |= ms[t]; D |= t[3]; I &= t[3]
        impl = [p for p in TT if ms[p] & ~u == 0]
        primes = [p for p in impl if not any(q != p and bleq(p, q) for q in impl)]
        ND = popcount(D); E0 = D & ~I                            # the atoms that some member allows and another excludes
        bad['a'] += any(p[3] & ~D for p in impl)
        bad['meet of the bounds'] += any(I & ~p[3] for p in primes)
        c = max((sum(1 for x in p[2] if x not in p[0]) for p in primes), default=0)
        W = max((bweight(p, excluded(T)) for p in primes), default=0)
        bad['b'] += W > (n + c) * ceillog2(ND) + popcount(E0)
        bad['c'] += len(primes) > BELL[n] * 2 ** (ND * n) * 2 ** popcount(E0)
    print(f"  atoms {ttc.W.m}, arity {n}: {len(typings_)} typings; violations: " + ", ".join(f"({k_}) {v}" for k_, v in bad.items()), flush=True)

def different_atoms():
    syms = ['a', 'b', 'c']; P = Setting(syms, lambda v: sum(v.values()) <= 1)
    def program(W):
        f = None
        for s in syms:
            u = W.sym[s]; nu = W.neg(u)
            g = ('or', ('and', ('lit', 0, u), ('lit', 1, nu)), ('and', ('lit', 0, nu), ('lit', 1, u)))
            f = g if f is None else ('or', f, g)
        return f
    t0 = time.time()
    ttc.W = P.free; TF = typing(program(P.free), 2); late = P.cut(TF)
    ttc.W = P.mod; TH = typing(program(P.mod), 2)
    def expected(W): return frozenset(bmk([s, W.neg(s)]) for s in range(1, W.top))
    ok_h = TH == expected(P.mod); ttc.W = P.free; ok_f = TF == expected(P.free)
    print(f"  'x and y lie in different atoms' over {len(syms)} symbols: {len(TH)} members modulo a hierarchy with {P.mod.m} atoms, "
          f"{len(TF)} without the hierarchy; they are the TTCs (s, not s): {ok_h and ok_f}; "
          f"the hierarchy-free typing cut down to h is the typing modulo H: {P.as_free(TH) == late} ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    disjoint = lambda v: not (v['a'] and v['b'])
    one_of_three = lambda v: sum(v.values()) <= 1
    tree = lambda v: (not v['b'] or v['a']) and (not v['c'] or v['a']) and not (v['b'] and v['c'])   # b and c are disjoint subtypes of a
    print("(1) Lemma 12 and Theorem 6 on typings")
    typings(['a', 'b'], disjoint, [0, 1, 2], 1500, 1, 0.3)
    typings(['a', 'b', 'c'], one_of_three, [0, 1], 400, 2, 0.3)
    typings(['a', 'b', 'c'], tree, [0, 1], 400, 3, 0.3)
    typings(['a', 'b', 'c'], one_of_three, [1, 2], 120, 4, 0.0)       # typings without bounds of their own
    print("(2) Lemma 12(b): the operations of Section 2")
    operations(['a', 'b'], disjoint, 2, 500, 11)
    operations(['a', 'b'], disjoint, 3, 400, 12)
    operations(['a', 'b', 'c'], tree, 2, 300, 13)
    complement(['a', 'b'], disjoint, [0, 1, 2], 400, 14)
    complement(['a', 'b', 'c'], tree, [0, 1], 200, 15)
    print("(3) Theorem 6 on type programs")
    programs(['a', 'b'], disjoint, 2, 500, 3, 31)
    programs(['a', 'b'], disjoint, 3, 300, 4, 32)
    programs(['a', 'b', 'c'], tree, 2, 200, 3, 33)
    programs(['a', 'b'], disjoint, 3, 200, 3, 34, arity=1)
    programs(['a', 'b'], disjoint, 4, 60, 3, 35, arity=2)
    strengthening(['a', 'b'], disjoint, lambda v: v['a'] or v['b'], 2, 400, 3, 41)
    strengthening(['a', 'b', 'c'], lambda v: not v['b'] or v['a'], lambda v: not (v['b'] and v['c']), 2, 300, 3, 42)
    print("(4) Lemma 13: meets of saturated typings")
    meets(['a', 'b'], disjoint, [0, 1, 2], 1500, 5)
    meets(['a', 'b'], None, [0, 1, 2], 800, 6)
    print("(5) Proposition 3")
    proposition_3(['a'], None, 1, 3, None)
    proposition_3(['a'], None, 2, 2, None)
    proposition_3(['a', 'b'], disjoint, 1, 2, None)
    proposition_3(['a', 'b'], disjoint, 2, 3, 300)
    print("(6) the cost of binding late")
    different_atoms()

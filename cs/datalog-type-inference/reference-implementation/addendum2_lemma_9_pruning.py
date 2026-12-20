"""Lemma 9 of the second addendum (pruning) on random pairs of bounded TTCs.

Checks the rules (a) to (e) on every consensus of the first form, with all J, S and S', and
rule (f) on tau (+)^beta tau' for every atom beta inside the bound of tau' and outside the
bound of tau.  Also checks their consequence: every member of the unpruned family Cons that is
not below an operand is below a member of the family that Algorithm 1 returns.

Expected: 4,000 pairs and no violation of any rule; 4,553 members of the unpruned families
that are not below an operand, each below a member of the pruned family; the unpruned families
have 17,005 members in all and the pruned ones 3,447.
"""
import random
import bounded, ttc
from bounded import *
from bounded_randgen import rand_bttc

if __name__ == "__main__":
    random.seed(21)
    rules = ['a', 'b', 'c', 'd', 'e, class', 'e, constraint', 'f']
    tried = {k: 0 for k in rules}; bad = {k: 0 for k in rules}
    tot = uncovered = fam_full = fam_pruned = pairs = 0
    for syms, h, trials in ((['a', 'b'], None, 2500), (['a', 'b', 'c'], lambda v: not (v['a'] and v['c']), 1500)):
        ttc.W = World(syms, h) if h else World(syms); top = ttc.W.top
        for _ in range(trials):
            n = random.choice([1, 2, 3])
            t1, t2 = rand_bttc(n, pbound=0.7), rand_bttc(n, pbound=0.7)
            if degenerate(t1) or degenerate(t2): continue
            pairs += 1
            c1, p1, C1, d1 = t1; c2, p2, C2, d2 = t2; e0 = d1 & d2
            q = closure(n, ppairs(t1) + ppairs(t2))
            m = [c1[i] & c2[i] & e0 for i in range(n)]
            meet_type = {}                                   # the meet type of each class of q
            for i in range(n): meet_type[q[i]] = meet_type.get(q[i], e0) & m[i]
            # the consequence: every useful member of Cons is below a member of Consensus
            full = cons_full(t1, t2); pruned, _ = bconsensus(t1, t2)
            fam_full += len(full); fam_pruned += len(pruned)
            for x in full:
                if bleq(x, t1) or bleq(x, t2): continue
                tot += 1
                if not any(bleq(x, y) for y in pruned): uncovered += 1
            # the rules for the first form
            for J in allJ(n):
                if not J: continue
                for S1 in subsets(C1):
                    X = top
                    for j in J: X &= c1[j]
                    for c in S1: X &= c
                    for S2 in subsets(C2):
                        Xp = top
                        for j in J: Xp &= c2[j]
                        for c in S2: Xp &= c
                        x = bconsJS(t1, t2, J, S1, S2)
                        # (a) S may be closed with respect to X & d'
                        Sbar = frozenset(c for c in C1 if (X & d2) & ~c == 0)
                        if Sbar != S1 and S1 <= Sbar:
                            tried['a'] += 1; bad['a'] += not (degenerate(x) or bleq(x, bconsJS(t1, t2, J, Sbar, S2)))
                        # (b) a constraint witnessed by a column outside J need not be discharged
                        for c in S1:
                            if any(m[k] & ~c == 0 for k in range(n) if k not in J):
                                tried['b'] += 1; bad['b'] += not (degenerate(x) or bleq(x, bconsJS(t1, t2, J, S1 - {c}, S2)))
                        # (c) if X & d' <= X', the consensus is below the second operand
                        if (X & d2) & ~Xp == 0:
                            tried['c'] += 1; bad['c'] += not (degenerate(x) or bleq(x, t2))
                        # (d) J may be closed under the classes of q
                        for j in J:
                            for jp in range(n):
                                if jp not in J and q[jp] == q[j]:
                                    tried['d'] += 1; bad['d'] += not (degenerate(x) or bleq(x, bconsJS(t1, t2, J | {jp}, S1, S2)))
                        # (e) a class of q disjoint from J with meet type bottom
                        if any(meet_type[q[i]] == 0 and all(q[k] != q[i] for k in J) for i in range(n) if i not in J):
                            tried['e, class'] += 1; bad['e, class'] += not degenerate(x)
                        # (e) a constraint that is not discharged and is disjoint from the other bound
                        if any(c & d2 == 0 for c in C1 - S1):
                            tried['e, constraint'] += 1; bad['e, constraint'] += not degenerate(x)
            # (f) for the third form on an atom
            for beta in atoms_of(d2 & ~d1):
                x = bconsB(t1, t2, beta)
                G = [c for c in C2 if beta & ~c == 0 and c not in c2]      # the proper constraints of t2 above beta
                tried['f'] += 1
                if not G:
                    bad['f'] += not (degenerate(x) or bleq(x, t2))
                else:
                    b0 = top
                    for c in G: b0 &= c
                    bad['f'] += not (degenerate(x) or bleq(x, bconsB(t1, t2, b0)))
    print(f"pairs: {pairs}")
    for k in rules: print(f"  rule ({k}): {bad[k]} violations in {tried[k]} instances")
    print(f"members of the unpruned families not below an operand: {tot}; not below a member of the pruned family: {uncovered}")
    print(f"family sizes summed over the pairs: unpruned {fam_full}, pruned {fam_pruned}")

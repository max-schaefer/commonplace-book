"""The pruning rules behind Lemma 8 of the addendum, on random pairs of TTCs, for the repaired
consensus with explicit S1 and S2.

The rules are named after the items of the paper's Lemma 17 that they restate:

    1           part (e): a column with meet type bottom outside J makes the result degenerate
    2, 4'       part (c): X <= X' or X' <= X puts the result below an operand
    5           part (d): J may be closed under the classes of the meet partition
    S-implied   part (a): constraints above X may be added to S
    3'          a corrected form of item 3, which the addendum does not use

Part (b) is covered by addendum_pruned_family.py.  Expected: no violations.
"""
import ttc, random
from ttc import *
from randgen import rand_ttc

random.seed(4)
ttc.W = World(['a', 'b']); W = ttc.W
bad = {k: 0 for k in ['1', '2', "3'", "4'", '5', 'S-implied']}
tried = dict.fromkeys(bad, 0)
for _ in range(4000):
    n = random.choice([1, 2, 3])
    t1, t2 = rand_ttc(n), rand_ttc(n)
    c1, c2 = t1[0], t2[0]
    Nbot = {i for i in range(n) if c1[i] & c2[i] == 0}
    cl = closure(n, ppairs(t1) + ppairs(t2))
    for J in allJ(n):
        if not J: continue
        L = R = W.top
        for j in J: L &= c1[j]; R &= c2[j]
        for S1 in subsets(t1[2]):
            A = L
            for c in S1: A &= c
            for S2 in subsets(t2[2]):
                B = R
                for c in S2: B &= c
                x = consJS(t1, t2, J, S1, S2)
                if not Nbot <= J:                                   # item 1
                    tried['1'] += 1; bad['1'] += not degenerate(x)
                if A == 0 or B == 0:                                # item 2 (with restricted conjunctions)
                    tried['2'] += 1; bad['2'] += not (degenerate(x) or leq(x, t1) or leq(x, t2))
                if A & ~B == 0 or B & ~A == 0:                      # item 4'
                    tried["4'"] += 1; bad["4'"] += not (degenerate(x) or leq(x, t1) or leq(x, t2))
                for l in range(n):                                  # item 3' (corrected hypothesis)
                    if l not in J and (A | B) & ~(c1[l] & c2[l]) == 0:
                        tried["3'"] += 1
                        y = consJS(t1, t2, J | {l}, S1, S2)
                        bad["3'"] += not (degenerate(y) or leq(y, x))
                for j in J:                                         # item 5
                    for jp in range(n):
                        if jp not in J and cl[j] == cl[jp]:
                            tried['5'] += 1
                            bad['5'] += not (degenerate(x) or leq(x, consJS(t1, t2, J | {jp}, S1, S2)))
                # constraints already implied by the J-conjunction may always be put into S
                for c in t1[2] - S1:
                    if A & ~c == 0:
                        tried['S-implied'] += 1
                        bad['S-implied'] += not (degenerate(x) or leq(x, consJS(t1, t2, J, S1 | {c}, S2)))
for k in bad: print(f"  rule {k:15s}: {bad[k]} violations in {tried[k]} instances")

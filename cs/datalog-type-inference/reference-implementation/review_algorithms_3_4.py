"""Section 2 of the review: Algorithms 3 and 4 of the paper lose useful consensus TTCs.

For four small instances and for 6,000 random pairs of TTCs, lists the column sets whose
consensus is useful (neither degenerate nor below an operand) but not below anything the
algorithm returns: for the algorithm as printed, and with the three corrections of
paper_algorithms.py switched on one after another.

Expected on the random pairs: 2145, 23, 1 and 0 of 6000.
"""
import ttc, random, itertools
from ttc import *
from randgen import rand_ttc
from paper_algorithms import alg3, lost

variants = [("as printed", dict()),
            ("base case i=n+1", dict(base_fix=True)),
            ("i=n+1, without rule 3", dict(base_fix=True, rule3=False)),
            ("i=n+1, without rule 3, l/r over whole class", dict(base_fix=True, rule3=False, lr_fix=True))]

print("=== Fig.5 with overlapping a,b: (a,a) and (b,b) ===")
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']
for name, kw in variants:
    print(f"  {name:45s} useful consensus index sets lost: {lost(2, mk([a, a]), mk([b, b]), **kw)}")
print("=== Fig.5 with disjoint a,b (as drawn) ===")
ttc.W = World(['a', 'b'], lambda v: not (v['a'] and v['b'])); a, b = ttc.W.sym['a'], ttc.W.sym['b']
for name, kw in variants:
    print(f"  {name:45s} lost: {lost(2, mk([a, a]), mk([b, b]), **kw)}")
print("=== unary: (a) and (b), overlapping ===")
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']
for name, kw in variants:
    print(f"  {name:45s} lost: {lost(1, mk([a]), mk([b]), **kw)}")
print("=== stale l/r: (a,a | 1~2) and (b,c), H: a -> b ===")
ttc.W = World(['a', 'b', 'c'], lambda v: (not v['a']) or v['b']); S_ = ttc.W.sym; a, b, c = (S_[k] for k in 'abc')
for name, kw in variants:
    print(f"  {name:45s} lost: {lost(2, mk([a, a], [(0, 1)]), mk([b, c]), **kw)}")

print("=== random pairs: how often does each variant lose a useful consensus? ===")
ttc.W = World(['a', 'b', 'c'])
random.seed(5)
pairs = [(n, rand_ttc(n), rand_ttc(n)) for n in [random.choice([1, 2, 3]) for _ in range(6000)]]
for name, kw in variants:
    cnt = sum(1 for n, t1, t2 in pairs if lost(n, t1, t2, **kw))
    print(f"  {name:45s} pairs with a lost useful consensus: {cnt}/{len(pairs)}")

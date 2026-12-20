"""Section 1 of the review, exhaustively: both readings of Definition 7 miss implicants.

Runs the exhaustive part of addendum_theorem_1_exhaustive.py for Definition 7 as printed and
for Reading B.  Then prints the prime implicants of {(T | {a,b}), (c)}: four pairwise
incomparable TTCs from one pair, so no single-valued consensus can be complete.

Expected: missed = 14, 1521, 6966 as printed and 6, 431, 5382 for Reading B.
"""
import ttc, sys
from ttc import *
from addendum_theorem_1_exhaustive import run
one = (['a'], None); three = (['a', 'b'], lambda v: not (v['a'] and v['b']))
for mode in ['literal', 'drop']:
    print("mode =", mode)
    run("exhaustive", *one, 1, [1, 2, 3, 4], mode=mode)
    run("exhaustive", *one, 2, [1, 2, 3], mode=mode)
    run("exhaustive", *three, 1, [1, 2], mode=mode)

# the example with four incomparable prime implicants from one pair
print("\nprime implicants of {(T | {a,b}), (c)}:")
ttc.W = World(['a', 'b', 'c']); S_ = ttc.W.sym; a, b, c = (S_[k] for k in 'abc'); top = ttc.W.top
def nm(x):
    names = {top: 'T', a: 'a', b: 'b', c: 'c', a | c: 'a|c', b | c: 'b|c', (a & b) | c: '(a&b)|c', a & b: 'a&b', a | b: 'a|b', a | b | c: 'a|b|c'}
    return names.get(x, bin(x))
T2 = {mk([top], C=[a, b]), mk([c])}
S = sat(T2, 1, 'multi')
for t in sorted(S, key=repr):
    print("  (", nm(t[0][0]), "|", sorted(nm(x) for x in t[2]), ")")
print("  semantics preserved:", entails(S, T2, 1) and entails(T2, S, 1), " pairwise incomparable:", all(not leq(x, y) for x in S for y in S if x != y))

"""Two instances from section 2 of the review.

A three-column pair for which Algorithm 4 loses the consensus over all three columns until l
and r are maintained over whole classes, and the TTCs of Fig. 5, on which the claim of
Lemma 17(3) fails although its hypothesis holds.
"""
import ttc
from ttc import *
from paper_algorithms import alg3, lost
# H: c -> a ; tau = (a, a, b | 1~2), tau' = (T, c, T | 1~3)
ttc.W = World(['a', 'b', 'c'], lambda v: (not v['c']) or v['a']); S_ = ttc.W.sym; a, b, c = (S_[k] for k in 'abc'); T = ttc.W.top
t1 = mk([a, a, b], [(0, 1)]); t2 = mk([T, c, T], [(0, 2)])
x = consJ(t1, t2, frozenset({0, 1, 2}))
print("consensus over {1,2,3} = column", "(a&b)|c" if x[0][0] == (a & b) | c else x[0][0], " useful:", not (leq(x, t1) or leq(x, t2)), " sound:", entails({x}, {t1, t2}, 3))
for name, kw in [("as printed", {}), ("i=n+1", dict(base_fix=True)), ("i=n+1, no rule 3", dict(base_fix=True, rule3=False)),
                 ("i=n+1, no rule 3, l/r over class", dict(base_fix=True, rule3=False, lr_fix=True))]:
    print(f"  {name:35s} lost: {lost(3, t1, t2, **kw)}")

# Lemma 17(3) on the paper's Fig. 5 TTCs, J={1}, l=2
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']
t1, t2 = mk([a, a]), mk([b, b])
big, small = consJ(t1, t2, frozenset({0, 1})), consJ(t1, t2, frozenset({0}))
print("Lemma 17(3) hypothesis holds (a<:a, b<:b); claim t(+){1,2}t' <: t(+){1}t' :", leq(big, small),
      " semantic entailment:", entails({big}, {small}, 2))

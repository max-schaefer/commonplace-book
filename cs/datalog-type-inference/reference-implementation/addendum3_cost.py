"""The cost remark in Section 3 of the third addendum: the lower type of a chain of joins.

For the chain  e(x,y1) & e(y1,y2) & ... & e(y(k-1),yk)  with only x visible, the script counts
how often the rules (L1) to (L9) are applied when the lower types of repeated subformulas are
shared between the recursive calls, as `two_sided.lower` does, and the number of nodes of the
lower type that comes out.  The schema is S(e) = (a, b).

Expected: for k = 2, 4, ..., 16 the rules are applied 2^k - 1 times, and the lower type has
5k - 4 nodes.
"""
import time
import ttc
from ttc import World
from pretty import namer
import two_sided
from two_sided import show

def chain(k):
    vs = ['x'] + [f"y{i}" for i in range(1, k + 1)]
    f = ('ext', 'e', (vs[0], vs[1]))
    for i in range(1, k): f = ('and', f, ('ext', 'e', (vs[i], vs[i + 1])))
    return f

def nodes(f):
    return 1 + sum(nodes(g) for g in f[1:] if isinstance(g, tuple) and g and isinstance(g[0], str))

if __name__ == "__main__":
    ttc.W = World(['a', 'b']); W = ttc.W; a, b = W.sym['a'], W.sym['b']; S = {'e': (a, b)}
    applied = [0]; rules = two_sided.lower_rules
    def counting(f, V, S, memo):
        applied[0] += 1
        return rules(f, V, S, memo)
    two_sided.lower_rules = counting
    print(f"k = 3: {show(two_sided.lower(chain(3), {'x'}, S), namer())}")
    for k in range(2, 17, 2):
        applied[0] = 0; t0 = time.time(); lo = two_sided.lower(chain(k), {'x'}, S)
        print(f"  k = {k}: {applied[0]} rule applications, 2^k - 1 = {2 ** k - 1}; "
              f"{nodes(lo)} nodes, 5k - 4 = {5 * k - 4}  ({time.time() - t0:.1f}s)", flush=True)

"""Example 8 of the addendum: the fixpoint iteration of Algorithm 3 for the type program

    [ s(x,y) == x = y  or  exists z. a(x) & b(z) & s(z,y) ] s(x,y),

carried out by hand with the operations of typing_ops.py.  Expected: the typing is stable
from the second iterate on and equals the typing of x = y | a(x) & b(y).
"""
import ttc
from ttc import *
from repaired import *
from typing_ops import *
from pretty import namer, show

# s(x,y) == x = y  or  exists z. a(x) & b(z) & s(z,y)      (type of the reflexive transitive closure of e : (a,b))
ttc.W = World(['a', 'b']); a, b = ttc.W.sym['a'], ttc.W.sym['b']; top = ttc.W.top
nm = namer()
X, Y, Z = 0, 1, 2
eq = {mk([top, top, top], [(X, Y)])}
ax = {mk([a, top, top])}; bz = {mk([top, top, b])}
R = frozenset()
i = 0
while True:
    body = tjoin(eq, forget(tmeet(tmeet(ax, bz), inst(R, (Z, Y), 3)), Z))
    R2, _, _ = saturate(drop(body, Z))
    i += 1
    print(f"iterate {i}:", "; ".join(show(t, nm) for t in sorted(R2, key=repr)))
    if R2 == R: break
    R = R2
target = reduce_typing({mk([top, top], [(0, 1)]), mk([a, b])})
print("equals typing of  x=y | a(x)&b(y):", R == saturate(target)[0])


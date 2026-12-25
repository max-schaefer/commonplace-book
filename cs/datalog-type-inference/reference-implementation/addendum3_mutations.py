"""The soundness check of the third addendum notices wrong rules.

Each variant below changes one rule of the calculus into a plausible rule that is not sound, by
replacing one piece of the source text of two_sided.py.  The check of addendum3_soundness.py,
part (1), is then run with the changed module, on 400 random programs, on 300 programs that
define a binary relation and use its projections, and on 300 programs with many equalities,
with 12 databases each.  The last variant changes the replacement of relations by their bodies
and is run through part (2).

Expected: with the rules as they are, no violation; every one of the seventeen variants of the
rules produces violations; the variant of the replacement changes the truth value of the
hand-made case of part (2).  The random programs of part (2) do not notice that variant.
"""
import os, time, types
import two_sided
from addendum3_soundness import run, inlining, EQUALITIES

SOURCE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'two_sided.py')).read()

VARIANTS = [
    ("(T1), a literal of a hidden variable: true",
     "        return g if g[1] in V else exists([g[1]], g)\n",
     "        return g if g[1] in V else TOP\n"),
    ("(T3), an extensional with two fixed columns: the conjunction of their column types",
     "        if len(W) >= 2: return BOT\n",
     "        if len(W) >= 2: return exists(tied, conj_all(('lit', args[i], S[f[1]][i]) for i in W))\n"),
    ("(T3), a relation variable: the lower relation of the mirrored columns",
     "        if k == 'rel': return exists(tied, ('rel', (f[1], W), tuple(args[i] for i in W)))\n",
     "        if k == 'rel':\n"
     "            mirrored = tuple(sorted(len(args) - 1 - i for i in W))\n"
     "            return exists(tied, ('rel', (f[1], mirrored), tuple(args[i] for i in W)))\n"),
    ("(T3), a relation variable with no fixed column: true",
     "        if k == 'rel': return exists(tied, ('rel', (f[1], W), tuple(args[i] for i in W)))\n",
     "        if k == 'rel': return TOP if not W else exists(tied, ('rel', (f[1], W), tuple(args[i] for i in W)))\n"),
    ("(T3): a hidden variable in two columns does not fix them",
     "if x in V or args.count(x) > 1)     # the fixed columns\n",
     "if x in V)\n"),
    ("(T6), solving: an equality between two visible variables is solved as well",
     "        if x in V and y in V: left.append(c); continue\n",
     ""),
    ("(T6), solving: the equality is removed and nothing is renamed",
     "        for v, w in list(ren.items()):\n"
     "            if w == y: ren[v] = x\n"
     "        ren[y] = x\n",
     ""),
    ("(T6), solving: the visible side is renamed to the hidden one",
     "        if y in V: x, y = y, x                                   # now y is hidden\n",
     "        if x in V: x, y = y, x\n"),
    ("(T6): shared hidden variables are not made visible",
     "        res = exists(Z, conj_all(bound(side, c, V | Z, S, ren, memo) for c in cs))\n",
     "        res = conj_all(bound(side, c, V, S, ren, memo) for c in cs)\n"),
    ("(W): the witness is quantified existentially",
     "                    if y != x: body = disj(('lit', y, ttc.W.neg(types[l])), body)\n"
     "                term = conj(('lit', x, types[j]), forall(Y, body))\n",
     "                    if y != x: body = conj(('lit', y, types[l]), body)\n"
     "                term = conj(('lit', x, types[j]), exists(Y, body))\n"),
    ("(W): a witness term also when another argument is visible",
     "                if any(y in V for y in args if y != x): continue\n",
     ""),
    ("(W): the other conjuncts typed with the witnesses hidden",
     "                body = only_typed(bound('L', rest, V | set(args), S, ren, memo), set(Y))\n",
     "                body = only_typed(bound('L', rest, V | {x}, S, ren, memo), set(Y))\n"),
    ("(W): a witness term also for an atom with a hidden variable in two columns",
     "            if len(set(args)) < len(args): continue\n",
     ""),
    ("(T7), the upper type: the negated upper type, as in the paper's rule read literally",
     "        if side == 'U': inner = replace_eq(bound('L', f[1], A, S, ren, memo), BOT)\n",
     "        if side == 'U': inner = replace_eq(bound('U', f[1], A, S, ren, memo), TOP)\n"),
    ("(T7), the upper type: equalities of the lower type replaced by 'true'",
     "replace_eq(bound('L', f[1], A, S, ren, memo), BOT)",
     "replace_eq(bound('L', f[1], A, S, ren, memo), TOP)"),
    ("(T7), the lower type: equalities of the upper type replaced by 'false'",
     "        else: inner = replace_eq(bound('U', f[1], A, S, ren, memo), TOP)\n",
     "        else: inner = replace_eq(bound('U', f[1], A, S, ren, memo), BOT)\n"),
    ("(T7): the hidden variables of the negated formula stay hidden",
     "        A = frozenset(inst(v) for v in fv(f[1]))\n",
     "        A = V\n"),
]

REPLACEMENT = ("a body put under a quantifier for one of its variable names, without renaming",
               "        if y in m.values():\n"
               "            taken = set(m.values()) | variables(f[2]); z = y + \"'\"\n"
               "            while z in taken: z += \"'\"\n"
               "            m[y] = z; y = z\n",
               "")

def variant(old, new):
    """The module two_sided with the text `old`, which must occur exactly once, replaced by `new`."""
    assert SOURCE.count(old) == 1, old
    module = types.ModuleType('two_sided_variant')
    exec(compile(SOURCE.replace(old, new), 'two_sided_variant', 'exec'), module.__dict__)
    return module

def violations(calc):
    runs = [run(400, 12, 1, calc=calc), run(300, 12, 3, definitions=True, calc=calc),
            run(300, 12, 4, calc=calc, mix=EQUALITIES)]
    return sum(n['bad_upper'] for n in runs), sum(n['bad_lower'] for n in runs)

if __name__ == "__main__":
    t0 = time.time()
    up, lo = violations(two_sided)
    print(f"the rules as they are: {up} violations of 'the closure implies the upper type', "
          f"{lo} of 'the lower type implies the closure'")
    caught = 0
    for name, old, new in VARIANTS:
        up, lo = violations(variant(old, new)); caught += (up + lo) > 0
        print(f"  {name}: {up} and {lo} violations", flush=True)
    print(f"{caught} of {len(VARIANTS)} variants of the rules produce violations")
    name, old, new = REPLACEMENT
    n = inlining(400, 12, 4, calc=variant(old, new))
    print(f"  {name}: the hand-made case has a {'different' if n['fixed'] else 'same'} truth value, "
          f"{n['different']} of {n['compared']} replacements in random programs differ")
    print(f"({time.time() - t0:.0f}s)")

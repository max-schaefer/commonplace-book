"""The soundness check of the third addendum notices wrong rules.

Each variant below changes one rule of the calculus into a plausible rule that is not sound, by
replacing one piece of the source text of two_sided.py.  The check of addendum3_soundness.py,
part (1), is then run with the changed module, on 400 random programs and on 300 programs that
define a binary relation and use its projections, with 12 databases each.  The last variant
changes the replacement of relations by their bodies and is run through part (2).

Expected: with the rules as they are, no violation; every one of the eleven variants of the
rules produces violations; the variant of the replacement changes the truth value of the
hand-made case of part (2).  The random programs of part (2) do not notice that variant.
"""
import os, time, types
import two_sided
from addendum3_soundness import run, inlining

SOURCE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'two_sided.py')).read()

VARIANTS = [
    ("(L3) with two visible columns: the conjunction of their column types",
     "            return ('ex', z, ('lit', z, S[f[1]][0]))\n        return BOT\n",
     "            return ('ex', z, ('lit', z, S[f[1]][0]))\n"
     "        return conj_all(('lit', args[i], S[f[1]][i]) for i in vis)\n"),
    ("(L3) with repeated arguments: typed like distinct ones",
     "        if len(set(args)) < len(args): return BOT\n        vis = ",
     "        vis = "),
    ("(L4): the projection to one column taken from the other column",
     "            return ('rel', (f[1], W), tuple(args[i] for i in W))\n",
     "            W2 = tuple(sorted(len(args) - 1 - i for i in W))\n"
     "            return ('rel', (f[1], W2), tuple(args[i] for i in W))\n"),
    ("(L4): the projection to no column taken as true",
     "            return ('rel', (f[1], W), tuple(args[i] for i in W))\n",
     "            if not W: return TOP\n"
     "            return ('rel', (f[1], W), tuple(args[i] for i in W))\n"),
    ("(L7): shared hidden variables are not made visible",
     "        res = exists(Z, conj_all(lower(c, V | Z, S, memo) for c in cs))\n",
     "        res = conj_all(lower(c, V, S, memo) for c in cs)\n"),
    ("(L7): the witness is quantified existentially",
     "                    if y != x: body = disj(('lit', y, ttc.W.neg(types[l])), body)\n"
     "                term = conj(('lit', x, types[j]), forall(Y, body))\n",
     "                    if y != x: body = conj(('lit', y, types[l]), body)\n"
     "                term = conj(('lit', x, types[j]), exists(Y, body))\n"),
    ("(L7): a witness term also when another argument is visible",
     "                if any(y in V for y in args if y != x): continue\n",
     ""),
    ("(L7): the other conjuncts typed with the witnesses hidden",
     "                body = only_typed(lower(rest, V | set(args), S, memo), set(Y))\n",
     "                body = only_typed(lower(rest, V | {x}, S, memo), set(Y))\n"),
    ("U(not chi): the negated upper type of chi, as in the paper's rule read literally",
     "    if k == 'not': return neg(replace_eq(lower(f[1], fv(f[1]), S), BOT))\n",
     "    if k == 'not': return neg(replace_eq(upper(f[1], S), TOP))\n"),
    ("U(not chi): equalities of the lower type replaced by 'true'",
     "neg(replace_eq(lower(f[1], fv(f[1]), S), BOT))",
     "neg(replace_eq(lower(f[1], fv(f[1]), S), TOP))"),
    ("(L8): equalities of the upper type replaced by 'false'",
     "neg(replace_eq(upper(f[1], S), TOP))",
     "neg(replace_eq(upper(f[1], S), BOT))"),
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
    a = run(400, 12, 1, calc=calc); b = run(300, 12, 3, definitions=True, calc=calc)
    return a['bad_upper'] + b['bad_upper'], a['bad_lower'] + b['bad_lower']

if __name__ == "__main__":
    t0 = time.time()
    up, lo = violations(two_sided)
    print(f"the rules as they are: {up} violations of 'phi implies U(phi)', {lo} of 'L_V(phi) implies the projection'")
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

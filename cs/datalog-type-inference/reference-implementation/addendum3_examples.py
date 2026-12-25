"""The examples of the third addendum, in the order and numbering of the document, with the
paragraph on equalities in Section 3, the remark after Proposition 3, and Proposition 4.

For each example the script prints the lower and the upper type that the calculus returns for a
set V of visible variables, and their typings, computed with the algorithm of the second
addendum.  It then compares the types with the closure of the program, 'exists (the free
variables outside V). phi', in databases that satisfy the exact-fit schema: for every set of at
most four inhabited atoms that the schema admits, a number of random databases with up to three
elements in each atom.  An abstract model is the atoms of the values of the variables in V,
which of them are equal, and the set of inhabited atoms.  Reported for each type:

    not invariant   abstract models on which the type formula takes both truth values, or on
                    which its typing and the formula disagree
    unsound         abstract models where the lower type holds and the closure fails in some
                    database, or the closure holds in some database and the upper type fails
    not tight       abstract models where the lower type fails although the closure holds in
                    all databases tried, or the upper type holds although it holds in none;
                    for such a model up to 600 further databases are tried first (20 in the
                    remark after Proposition 3, where the abstract model decides the program)

Expected: no type is unsound or fails to be invariant.  The types in the paragraph on
equalities, the types of Examples 1 to 6 and the lower types of Proposition 4 are tight on
every abstract model, and so are the upper types of Examples 7 to 9.  The exception in the
paragraph on equalities is the negated program with a quantifier between the equality and the
conjunction that shares its variable: neither of its types is tight, and both are once the
quantifier is moved out.  In Example 2 the type that the paper's rule gives when it is read
literally is unsound as an upper type.  In the remark after Proposition 3 neither type is
tight.  In Examples 7, 8 and 9 the lower type that the calculus returns is not tight, and the
lower type stated in the document is.
"""
import random, itertools
import ttc
from ttc import World
from bounded import bshow, bsatisfies
from pretty import namer
from two_sided import (lower, upper, holds, projection_holds, distinct, random_database, abstract, show,
                       typing_of, entails, schema_formula, conj, disj, BOT)

def pool(S, rnd, per_set=40):
    """For every set of at most four atoms that the schema admits, per_set random databases
    with exactly these atoms inhabited."""
    W = ttc.W; dbs = []
    for k in range(1, 5):
        for A in itertools.combinations(range(W.m), k):
            if random_database(random.Random(0), S, inhabited=list(A)) is None: continue
            for _ in range(per_set): dbs.append(random_database(rnd, S, max_copies=3, inhabited=list(A)))
    return dbs

def compare(phi, V, ty, kind, dbs, S, retries=600):
    """The type formula ty against 'exists (the other free variables). phi' on the abstract
    models over V; kind is 'lower' or 'upper'.  Returns the number of abstract models and the
    counts (not invariant, unsound, not tight)."""
    V = sorted(V); val = {}; tv = {}
    T = typing_of(ty, V)
    def look(db, only=None):
        for t in itertools.product(range(len(db[0])), repeat=len(V)):
            s = dict(zip(V, t)); m = abstract(db, s, V)
            if only is not None and m != only: continue
            val.setdefault(m, set()).add(projection_holds(phi, V, db, s))
            tv.setdefault(m, set()).add(holds(ty, db, s))
    for db in dbs: look(db)
    if kind == 'lower': loose = lambda m: True not in tv[m] and False not in val[m]
    else: loose = lambda m: False not in tv[m] and True not in val[m]
    rnd = random.Random(len(val))
    for m in sorted(val, key=repr):
        for _ in range(retries):
            if not loose(m): break
            look(random_database(rnd, S, max_copies=3, inhabited=sorted(m[2])), only=m)
    in_typing = lambda m: any(bsatisfies(t, m[0], m[1], sum(1 << x for x in m[2])) for t in T)
    variant = sum(len(tv[m]) > 1 or (True in tv[m]) != in_typing(m) for m in val)
    if kind == 'lower': unsound = sum(True in tv[m] and False in val[m] for m in val)
    else: unsound = sum(True in val[m] and False in tv[m] for m in val)
    return len(val), (variant, unsound, sum(loose(m) for m in val))

def verdict(counts):
    return f"not invariant {counts[0]}, unsound {counts[1]}, not tight {counts[2]}"

def typing_text(f, free, nm):
    return '{' + ', '.join(sorted(bshow(t, nm) for t in typing_of(f, free))) + '}'

def example(title, phi, V, S, dbs, nm, retries=600):
    """Print the lower and the upper type of phi on V, and how they compare with its closure."""
    V = sorted(V); lo = lower(phi, V, S); up = upper(phi, S, V)
    print(f"  {title}")
    n, c = compare(phi, V, lo, 'lower', dbs, S, retries)
    print(f"    lower type on {{{', '.join(V)}}}: {show(lo, nm)}")
    print(f"      typing {typing_text(lo, V, nm)}; {verdict(c)} ({n} abstract models)")
    n, c = compare(phi, V, up, 'upper', dbs, S, retries)
    print(f"    upper type on {{{', '.join(V)}}}: {show(up, nm)}")
    print(f"      typing, with the schema, {typing_text(conj(up, schema_formula(S)), V, nm)}; {verdict(c)}")
    return lo, up

def stated(text, phi, V, ty, kind, dbs, S):
    n, c = compare(phi, V, ty, kind, dbs, S)
    print(f"    the {kind} type {text}: {verdict(c)}")

if __name__ == "__main__":
    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc'); nm = namer()
    S = {'e': (a, b), 'f': (c, a)}
    dbs = pool(S, random.Random(7)); small = pool(S, random.Random(9), per_set=12)
    print(f"schema: e has the column types (a, b), f has (c, a); {len(dbs)} databases, "
          f"and {len(small)} for the programs with two free variables")
    E = lambda *args: ('ext', 'e', args)
    F = lambda *args: ('ext', 'f', args)
    lit = lambda x, t: ('lit', x, t)

    print("Example 1: a projection and its negation")
    p1 = ('ex', 'y', E('x', 'y'))
    example("e(x,y)", E('x', 'y'), {'x', 'y'}, S, small, nm)
    example("e(x,y), projected", E('x', 'y'), {'x'}, S, dbs, nm)
    example("ex y. e(x,y)", p1, {'x'}, S, dbs, nm)
    example("~ex y. e(x,y)", ('not', p1), {'x'}, S, dbs, nm)

    print("Equalities (the paragraph in Section 3)")
    q1 = ('ex', 'y', ('and', lit('y', c), ('eq', 'x', 'y')))
    example("ex y. c(y) & x = y", q1, {'x'}, S, dbs, nm)
    example("~ex y. c(y) & x = y", ('not', q1), {'x'}, S, dbs, nm)
    example("e(x,x), that is ex x'. e(x,x') & x = x'", distinct(E('x', 'x')), {'x'}, S, dbs, nm)
    example("e(x,x) with x hidden", distinct(E('x', 'x')), set(), S, dbs, nm)
    example("~e(x,x)", ('not', distinct(E('x', 'x'))), {'x'}, S, dbs, nm)
    example("x = y & c(x)", ('and', ('eq', 'x', 'y'), lit('x', c)), {'x', 'y'}, S, small, nm)
    example("x = y & c(x), projected", ('and', ('eq', 'x', 'y'), lit('x', c)), {'y'}, S, dbs, nm)
    q2 = ('ex', 'y', ('and', lit('y', c), ('ex', 'z', ('and', ('eq', 'x', 'y'), lit('z', a)))))
    q3 = ('ex', 'y', ('ex', 'z', ('and', ('and', lit('y', c), ('eq', 'x', 'y')), lit('z', a))))
    example("ex y. c(y) & ex z. (x = y & a(z)), with a quantifier in between", q2, {'x'}, S, dbs, nm)
    example("~ex y. c(y) & ex z. (x = y & a(z))", ('not', q2), {'x'}, S, dbs, nm)
    example("ex y,z. c(y) & x = y & a(z), with the quantifier moved out", q3, {'x'}, S, dbs, nm)
    example("~ex y,z. c(y) & x = y & a(z)", ('not', q3), {'x'}, S, dbs, nm)

    print("Example 2: the counterexample of the review")
    p2 = distinct(('not', ('def', 'r', ('p',), E('p', 'p'), ('rel', 'r', ('x',)))))
    example("~[r(p) == e(p,p)] r(x)", p2, {'x'}, S, dbs, nm)
    stated("~(a & b)(x) of the paper's rule, read literally", p2, {'x'}, lit('x', W.neg(a & b)), 'upper', dbs, S)
    example("~[r(p) == ex q. e(p,q)] r(x)", ('not', ('def', 'r', ('p',), ('ex', 'q', E('p', 'q')), ('rel', 'r', ('x',)))),
            {'x'}, S, dbs, nm)

    print("Proposition 4: the witness rule for eight random type propositions t, in ex y. e(x,y) & t(y)")
    rnd4 = random.Random(5)
    for _ in range(8):
        t = rnd4.randrange(1, W.top)
        phi = ('ex', 'y', ('and', E('x', 'y'), lit('y', t)))
        lo = lower(phi, {'x'}, S); n, counts = compare(phi, {'x'}, lo, 'lower', dbs, S)
        print(f"    lower type {show(lo, nm)}: {verdict(counts)}")

    print("After Proposition 3: an equality without a variable of its own, under a negation")
    example("~ex y. y = z & y = w", ('not', ('ex', 'y', ('and', ('eq', 'y', 'z'), ('eq', 'y', 'w')))), {'w', 'z'}, S, small, nm,
            retries=20)

    print("Example 3: joins")
    p3a = ('ex', 'y', ('and', E('x', 'y'), lit('y', c)))
    p3b = ('ex', 'y', ('ex', 'z', ('and', E('x', 'y'), F('y', 'z'))))
    p3c = ('ex', 'y', ('and', E('x', 'y'), ('ex', 'z', ('and', F('y', 'z'), lit('z', b)))))
    example("ex y. e(x,y) & c(y)", p3a, {'x'}, S, dbs, nm)
    example("ex y,z. e(x,y) & f(y,z)", p3b, {'x'}, S, dbs, nm)
    example("ex y. e(x,y) & ex z. f(y,z) & b(z)", p3c, {'x'}, S, dbs, nm)

    print("Example 4: the flip of a conditional lower type")
    p4 = ('and', lit('x', a), ('not', p3a))
    lo, up = example("a(x) & ~ex y.(e(x,y) & c(y))", p4, {'x'}, S, dbs, nm)
    simple = conj(lit('x', a), ('ex', 'z', lit('z', b & W.neg(c))))
    print(f"    the upper type is equivalent, under the schema, to a(x) & ex z. (b & ~c)(z): "
          f"{entails(up, simple, ['x'], S) and entails(simple, up, ['x'], S)}")

    print("Example 5: recursion, with a lower relation for each set of columns")
    tc = lambda rest: ('def', 's', ('p', 'q'), ('or', E('p', 'q'), ('ex', 'z', ('and', E('p', 'z'), ('rel', 's', ('z', 'q'))))), rest)
    simple = {(): ('ex', 'z', lit('z', a)), ('x',): lit('x', a), ('w',): lit('w', b), ('x', 'w'): BOT}
    names = {(): 'ex z. a(z)', ('x',): 'a(x)', ('w',): 'b(w)', ('x', 'w'): 'false'}
    for V in simple:
        lo = lower(tc(('rel', 's', ('x', 'w'))), V, S)
        print(f"    lower relation of s on the columns {{{', '.join(V)}}}: {show(lo, nm)}; equivalent to {names[V]}, "
              f"under the schema: {entails(lo, simple[V], list(V), S) and entails(simple[V], lo, list(V), S)}")
    p5 = tc(('ex', 'w', ('rel', 's', ('x', 'w'))))
    example("[s(p,q) == e(p,q) | ex z. e(p,z) & s(z,q)] ex w. s(x,w)", p5, {'x'}, S, dbs, nm)
    example("~[s(p,q) == e(p,q) | ex z. e(p,z) & s(z,q)] ex w. s(x,w)", ('not', p5), {'x'}, S, dbs, nm)

    print("Example 6: redundant conjuncts and empty programs")
    print(f"    U(a(x)) entails L(ex y. e(x,y)): {entails(upper(lit('x', a), S), lower(p1, {'x'}, S), ['x'], S)}")
    print(f"    U(a(x)) entails L(ex y,z. e(x,y) & f(y,z)): {entails(lit('x', a), lower(p3b, {'x'}, S), ['x'], S)}")
    ttc.W = World(['a', 'b', 'c'], lambda v: not v['b'] or v['c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    nmH = namer(); SH = {'e': (a, b), 'f': (c, a)}; dbsH = pool(SH, random.Random(8))
    q3a = ('ex', 'y', ('and', E('x', 'y'), lit('y', c)))
    q3b = ('ex', 'y', ('ex', 'z', ('and', E('x', 'y'), F('y', 'z'))))
    q4 = ('and', lit('x', a), ('not', q3a))
    print(f"  under the hierarchy 'every b is a c' ({len(dbsH)} databases):")
    lo, up = example("ex y,z. e(x,y) & f(y,z)", q3b, {'x'}, SH, dbsH, nmH)
    print(f"    U(a(x)) entails L(ex y,z. e(x,y) & f(y,z)): {entails(lit('x', a), lo, ['x'], SH)}")
    lo, up = example("a(x) & ~ex y.(e(x,y) & c(y))", q4, {'x'}, SH, dbsH, nmH)
    print(f"    the program is empty: its upper type has no typing under the schema: "
          f"{typing_of(conj(up, schema_formula(SH)), ['x']) == frozenset()}")

    ttc.W = World(['a', 'b', 'c']); W = ttc.W; a, b, c = (W.sym[k] for k in 'abc')
    print("Example 7: a disjunction")
    p7 = ('or', ('ex', 'y', ('and', E('x', 'y'), lit('y', c))), ('ex', 'v', ('and', E('x', 'v'), lit('v', W.neg(c)))))
    example("(ex y. e(x,y) & c(y)) | (ex v. e(x,v) & ~c(v))", p7, {'x'}, S, dbs, nm)
    stated("a(x)", p7, {'x'}, lit('x', a), 'lower', dbs, S)
    p7b = ('ex', 'y', ('and', E('x', 'y'), ('or', lit('y', c), lit('y', W.neg(c)))))
    example("ex y. e(x,y) & (c(y) | ~c(y))", p7b, {'x'}, S, dbs, nm)

    print("Example 8: a join that the calculus does not type")
    p8 = ('ex', 'z', ('and', E('x', 'z'), E('y', 'z')))
    example("ex z. e(x,z) & e(y,z)", p8, {'x', 'y'}, S, small, nm)
    stated("a(x) & x = y", p8, {'x', 'y'}, conj(lit('x', a), ('eq', 'x', 'y')), 'lower', small, S)

    print("Example 9: a recursion in which the witness rule is cut off")
    body = ('or', lit('p', c), ('ex', 'q', ('and', E('p', 'q'), ('rel', 'r', ('q',)))))
    p9 = ('def', 'r', ('p',), body, ('rel', 'r', ('x',)))
    example("[r(p) == c(p) | ex q. e(p,q) & r(q)] r(x)", p9, {'x'}, S, dbs, nm)
    best = disj(lit('x', c), conj(lit('x', a), ('all', 'y', lit('y', W.neg(b) | c))))
    stated("c(x) | (a(x) & all y. (~b | c)(y))", p9, {'x'}, best, 'lower', dbs, S)
    unfolded = ('or', lit('x', c), ('ex', 'u', ('and', E('x', 'u'), ('def', 'r', ('p',), body, ('rel', 'r', ('u',))))))
    lo, up = example("the same program with the definition unfolded once", unfolded, {'x'}, S, dbs, nm)
    print(f"    this lower type is equivalent to the stated one, under the schema: "
          f"{entails(lo, best, ['x'], S) and entails(best, lo, ['x'], S)}")

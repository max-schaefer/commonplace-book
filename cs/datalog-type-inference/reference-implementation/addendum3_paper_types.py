"""The remark after Definition 3 of the third addendum: for a program without negation the
upper type is the type of the paper.

The paper's type of a program is the program with every extensional atom replaced by the
conjunction of its column types.  For random programs without negation, generated as in
addendum3_soundness.py, for every set V of the free variables of a program phi and every
database of a pool of random databases:

    the upper type U_V(phi) holds under the same assignments as the closure
    'exists (the free variables outside V). (the paper's type of phi)'.

The same is checked for the two indices that rename one of the free variables x and y to the
other, against the paper's type of the program with that renaming carried out.  Neither side
mentions an extensional, so the databases matter only through their elements and atoms.

The second run uses programs that define a binary relation and then use its projections, and
in the third run more than a third of the leaves of a program are equalities.

Expected: 1,500 programs in three runs, of which 916 contain a definition; 4,903 pairs of a
program and a set V and 3,852 indices with a renaming; no difference.
"""
import random, itertools, time
import two_sided
from two_sided import holds, fv, distinct, rename, conj_all
from addendum3_soundness import program, with_definition, contains, setting, MIX, EQUALITIES

def paper_type(f, S):
    """The type of the paper for the program f without negation."""
    k = f[0]
    if k == 'ext': return conj_all(('lit', x, S[f[1]][i]) for i, x in enumerate(f[2]))
    if k in ('and', 'or'): return (k, paper_type(f[1], S), paper_type(f[2], S))
    if k == 'ex': return ('ex', f[1], paper_type(f[2], S))
    if k == 'def': return ('def', f[1], f[2], paper_type(f[3], S), paper_type(f[4], S))
    return f

def differences(reference, free, uppers, dbs):
    """The number of assignments on which an upper type differs from the closure of the formula
    `reference`, which has the free variables `free`.  uppers is a list of pairs (V, upper type)."""
    n = 0
    for db in dbs:
        D = range(len(db[0]))
        table = {t: holds(reference, db, dict(zip(free, t))) for t in itertools.product(D, repeat=len(free))}
        for V, up in uppers:
            pos = [free.index(v) for v in V]
            closure = {tuple(t[i] for i in pos) for t, truth in table.items() if truth}
            n += sum(holds(up, db, dict(zip(V, t))) != (t in closure) for t in itertools.product(D, repeat=len(V)))
    return n

def run(nprog, ndb, seed, depth=4, definitions=False, mix=MIX):
    rnd = random.Random(seed); S, props, dbs = setting(rnd, ndb)
    names = itertools.count(); n = dict(programs=0, definition=0, pairs=0, renamed=0, different=0)
    while n['programs'] < nprog:
        written = (with_definition(rnd, depth, names, S, props) if definitions
                   else program(rnd, depth, ['x', 'y'], {}, names, S, props, mix))
        if contains(written, 'not') or not contains(written, 'ext'): continue
        phi = distinct(written); n['programs'] += 1; n['definition'] += contains(phi, 'def')
        free = sorted(fv(phi))
        uppers = [(V, two_sided.upper(phi, S, V)) for k in range(len(free) + 1) for V in itertools.combinations(free, k)]
        n['pairs'] += len(uppers); n['different'] += differences(paper_type(phi, S), free, uppers, dbs)
        for src, dst in ((('x', 'y'), ('y', 'x')) if free == ['x', 'y'] else ()):
            ren = {src: dst}
            uppers = [(V, two_sided.bound('U', phi, V, S, ren, {})) for V in ((), (dst,))]
            n['renamed'] += len(uppers)
            n['different'] += differences(paper_type(rename(phi, ren), S), [dst], uppers, dbs)
    print(f"  {n['programs']} programs without negation ({n['definition']} with a definition), {ndb} databases; "
          f"{n['pairs']} pairs of a program and a set V and {n['renamed']} indices with a renaming; assignments "
          f"on which the upper type and the closure of the paper's type differ: {n['different']}", flush=True)

if __name__ == "__main__":
    t0 = time.time()
    run(600, 20, 1)
    run(500, 20, 3, definitions=True)
    run(400, 20, 4, mix=EQUALITIES)
    print(f"({time.time() - t0:.0f}s)")

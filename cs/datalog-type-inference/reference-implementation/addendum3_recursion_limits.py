"""Theorem 2 of the third addendum and the remark after it: with recursion, the best lower type
is not computable, and it depends on whether databases must be finite.

The schema is S(e) = (a, a) with exact fit, so every element of a has an e-successor in a.

(1) The program of the proof.  For a two-counter machine it derives conf(x, c1, c2, s): from the
    origin x, the machine reaches the state whose number is the distance from x to s with the
    counter values that are the distances from x to c1 and c2.  The script evaluates the rules
    on an initial segment of the chain 0 -> 1 -> 2 -> ..., which maps into every model at every
    element of a, and compares the derived configurations with a direct simulation of the
    machine.
(2) Over finite databases the chain closes into a cycle.  The program 'x reaches a cycle' holds
    at every element of a in every finite database that satisfies the schema, although it
    fails at every element of the infinite chain.

Expected: (1) for each of four machines the derived configurations are exactly the simulated
ones, and 'halt' is derived iff the machine halts; (2) 3,000 finite databases, the program
holds at all 6,713 elements of a.
"""
import random
import ttc
from ttc import World
from two_sided import holds, random_database, satisfies_schema

# ---------- (1) the reduction ----------

def rules(machine):
    """The Horn rules of the proof of Theorem 2.  machine[q] is ('inc', k, q1),
    ('jzdec', k, q0, q1) or ('halt',); k is 1 or 2.  st_q(x, s) says that s is q steps after x."""
    R = [(('st0', ('x', 'x')), [('a', ('x',))]),
         (('pos', ('x', 'c')), [('e', ('x', 'c'))]),
         (('pos', ('x', 'c')), [('pos', ('x', 'd')), ('e', ('d', 'c'))]),
         (('conf', ('x', 'x', 'x', 'x')), [('a', ('x',))])]
    for q in range(1, len(machine)):
        R.append(((f'st{q}', ('x', 's')), [(f'st{q - 1}', ('x', 'r')), ('e', ('r', 's'))]))
    for q, ins in enumerate(machine):
        cur = [('conf', ('x', 'c1', 'c2', 's')), (f'st{q}', ('x', 's'))]
        if ins[0] == 'halt':
            R.append((('halt', ('x',)), cur)); continue
        k = ins[1]; c = f'c{k}'
        new = lambda v: ('x', v, 'c2', 't') if k == 1 else ('x', 'c1', v, 't')
        if ins[0] == 'inc':
            R.append((('conf', new('n')), cur + [('e', (c, 'n')), (f'st{ins[2]}', ('x', 't'))]))
        else:
            zero = [('conf', ('x', 'x', 'c2', 's') if k == 1 else ('x', 'c1', 'x', 's')), (f'st{q}', ('x', 's'))]
            R.append((('conf', ('x', 'x', 'c2', 't') if k == 1 else ('x', 'c1', 'x', 't')),
                      zero + [(f'st{ins[2]}', ('x', 't'))]))
            R.append((('conf', new('n')), cur + [('pos', ('x', c)), ('e', ('n', c)), (f'st{ins[3]}', ('x', 't'))]))
    return R

def least_model(R, facts):
    """The least model of the rules over the facts, by naive iteration with an index on the
    first argument."""
    db = {p: set(ts) for p, ts in facts.items()}
    def matches(body, env):
        if not body:
            yield env; return
        (p, vs), rest = body[0], body[1:]
        tuples = db.get(p, ())
        if vs[0] in env: tuples = index.get((p, env[vs[0]]), ())
        for t in tuples:
            e = dict(env)
            if all(e.setdefault(v, d) == d for v, d in zip(vs, t)): yield from matches(rest, e)
    changed = True
    while changed:
        changed = False
        index = {}
        for p, ts in db.items():
            for t in ts: index.setdefault((p, t[0]), []).append(t)
        for head, body in R:
            for env in list(matches(body, {})):
                t = tuple(env[v] for v in head[1])
                if t not in db.setdefault(head[0], set()):
                    db[head[0]].add(t); changed = True
    return db

def simulate(machine, bound):
    """The configurations (state, c1, c2) that the machine reaches from (0, 0, 0) while both
    counters stay at most `bound`, and whether it halts among them."""
    q, c = 0, [0, 0]; seen = set()
    while (q, c[0], c[1]) not in seen:
        seen.add((q, c[0], c[1])); ins = machine[q]
        if ins[0] == 'halt': return seen, True
        k = ins[1] - 1
        if ins[0] == 'inc':
            if c[k] == bound: return seen, False
            c[k] += 1; q = ins[2]
        elif c[k] == 0: q = ins[2]
        else: c[k] -= 1; q = ins[3]
    return seen, False

MACHINES = {
    "counts to three, moves the first counter into the second, halts":
        [('inc', 1, 1), ('inc', 1, 2), ('inc', 1, 3), ('jzdec', 1, 5, 4), ('inc', 2, 3), ('halt',)],
    "doubles the first counter, starting from two, and halts":
        [('inc', 1, 1), ('inc', 1, 2), ('jzdec', 1, 5, 3), ('inc', 2, 4), ('inc', 2, 2), ('halt',)],
    "increments for ever":
        [('inc', 1, 1), ('inc', 2, 0), ('halt',)],
    "loops on a zero test and never reaches its halting state":
        [('jzdec', 1, 0, 1), ('halt',)],
}

def reduction(length=24):
    chain = {'a': {(i,) for i in range(length + 1)}, 'e': {(i, i + 1) for i in range(length)}}
    for name, machine in MACHINES.items():
        db = least_model(rules(machine), chain)
        derived = {(s, c1, c2) for (x, c1, c2, s) in db.get('conf', ()) if x == 0}
        simulated, halts = simulate(machine, length)
        shifted = {(s - 3, c1 - 3, c2 - 3) for (x, c1, c2, s) in db.get('conf', ()) if x == 3}
        within = {t for t in simulated if max(t) <= length - 3}
        print(f"  {name}: {len(derived)} configurations derived at the origin 0, equal to the simulated ones: "
              f"{derived == simulated}; at the origin 3, as far as the segment reaches: {within <= shifted <= simulated}; "
              f"halt derived: {(0,) in db.get('halt', ())}, machine halts: {halts}", flush=True)

# ---------- (2) finite databases ----------

def cycles(trials, seed):
    ttc.W = World(['a']); a = ttc.W.sym['a']; S = {'e': (a, a)}
    path = ('def', 'path', ('u', 'v'),
            ('or', ('ext', 'e', ('u', 'v')), ('ex', 'w', ('and', ('rel', 'path', ('u', 'w')), ('ext', 'e', ('w', 'v'))))),
            ('ex', 'v', ('and', ('or', ('rel', 'path', ('x', 'v')), ('eq', 'x', 'v')), ('rel', 'path', ('v', 'v')))))
    rnd = random.Random(seed); dbs = elements = holds_at = 0
    while dbs < trials:
        db = random_database(rnd, S, max_atoms=2, max_copies=5)
        if db is None: continue
        assert satisfies_schema(db, S); dbs += 1
        for d in range(len(db[0])):
            if (a >> db[0][d]) & 1:
                elements += 1; holds_at += holds(path, db, {'x': d})
    print(f"  {dbs} finite databases: 'x reaches a cycle' holds at {holds_at} of the {elements} elements of a", flush=True)

if __name__ == "__main__":
    print("(1) the program of the proof on a segment of the chain")
    reduction()
    print("(2) finite databases")
    cycles(3000, 1)

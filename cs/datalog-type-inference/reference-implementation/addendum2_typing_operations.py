"""The operations on bounded typings (bounded_typing_ops.py) against their semantic definitions.

On random instances, by enumerating abstract models: the complement of a typing with identity
partitions has the complementary set of models; forget_i expresses the existential quantifier;
the meet expresses the conjunction; saturation keeps the set of models; the typing of an
emptiness atom has the models in which no inhabited atom lies outside it; and the members with
the identity partition of the saturation of a typing with identity partitions have the models
of that typing.

Expected: 1,900 instances of each of the six checks, no failure.
"""
import itertools, random
import bounded, ttc
from bounded import *
from bounded_typing_ops import *
from bounded_randgen import rand_bttc

if __name__ == "__main__":
    random.seed(9)
    bad = dict.fromkeys(['complement', 'forget', 'meet', 'saturate', 'emptiness atom', 'identity part'], 0); cnt = dict.fromkeys(bad, 0)
    for syms, h, trials in ((['a'], None, 400), (['a', 'b'], lambda v: not (v['a'] and v['b']), 400), (['a', 'b'], None, 150)):
        ttc.W = World(syms, h) if h else World(syms); W = ttc.W
        for n in (1, 2):
            models = all_models(n); allm = (1 << len(models)) - 1
            for _ in range(trials):
                # complement of a typing with identity partitions
                T = breduce({rand_bttc(n, ident=True) for _ in range(random.randrange(1, 4))})
                cnt['complement'] += 1; bad['complement'] += models_of(bcompl(T, n), models) != allm & ~models_of(T, models)
                # forget: m satisfies forget_i(T) iff some m' agreeing with m outside column i satisfies T
                T = breduce({rand_bttc(n) for _ in range(random.randrange(1, 3))})
                i = random.randrange(n); F = bforget(T, i); mt = models_of(T, models); mf = models_of(F, models)
                ok = True
                for k, (alpha, e, A) in enumerate(models):
                    rest = [j for j in range(n) if j != i]
                    want = any((mt >> k2) & 1 and A2 == A and all(al2[j] == alpha[j] for j in rest)
                               and all((e2[j] == e2[j2]) == (e[j] == e[j2]) for j in rest for j2 in rest)
                               for k2, (al2, e2, A2) in enumerate(models))
                    if want != bool((mf >> k) & 1): ok = False
                cnt['forget'] += 1; bad['forget'] += not ok
                # meet and saturation preserve the semantics
                T2 = breduce({rand_bttc(n) for _ in range(random.randrange(1, 3))})
                cnt['meet'] += 1; bad['meet'] += models_of(btmeet(T, T2), models) != mt & models_of(T2, models)
                S, _, _ = bsaturate(T)
                cnt['saturate'] += 1; bad['saturate'] += models_of(S, models) != mt
                # emptiness atom
                t = random.randrange(0, W.top + 1)
                want = 0
                for k, (alpha, e, A) in enumerate(models):
                    if A & ~t == 0: want |= 1 << k
                cnt['emptiness atom'] += 1; bad['emptiness atom'] += models_of(ball(n, t), models) != want
                # a typing with identity partitions is equivalent to the identity-partition members of its saturation
                Tid = breduce({rand_bttc(n, ident=True) for _ in range(random.randrange(1, 4))})
                S, _, _ = bsaturate(Tid)
                cnt['identity part'] += 1; bad['identity part'] += models_of(identity_part(S), models) != models_of(Tid, models)
    for k in bad: print(f"{k}: {bad[k]} failures in {cnt[k]} instances")

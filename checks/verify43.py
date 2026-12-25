"""Reproducible tests for forest43.py. Run python verify43.py."""
from itertools import combinations, product
from random import Random
from functools import lru_cache
from forest43 import Instance, cost, join, four_exchange


def exact_packing(opts,n):
    by_v = [[] for _ in range(n)]
    for r,(w,_) in opts.items():
        by_v[(r&-r).bit_length()-1].append((r,w))

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        x = mask & -mask
        val = best(mask-x)
        for r,w in by_v[x.bit_length()-1]:
            if (mask&r)==r:
                val = max(val,w+best(mask-r))
        return val
    return best((1<<n)-1)


def exact_forest(g):
    # Nonnegative edge costs. Consider subsets in order of cardinality, so the
    # first optimum has no cycle, even when some edge costs are zero.
    best = None
    for k in range(min(len(g.E)+1,g.n)):
        for ids in combinations(range(len(g.E)),k):
            c = cost(g.E,ids)
            if (best is None or c < best[0]) and g.feasible(ids):
                best = (c,ids)
    return best


def check(g):
    z = g.solve(details=True)
    C,ids = exact_forest(g)
    opt_gain = exact_packing(z['options'],g.n)
    assert 2*(g.B-z['packing_bound']) >= opt_gain
    bsum, witness, rsum = 0,0,0
    for T in set(join(g.initial,g.E,ids)):
        edges = [i for i in ids if g.E[i][0] in T]
        edges.sort(key=lambda i:-g.E[i][2])
        a,b,d = ([g.E[i][2] for i in edges]+[0,0,0])[:3]
        bsum += b
        c = cost(g.E,edges)
        r = c-a-b
        rsum += r
        R = sorted(T,key=lambda v:g.rank[v],reverse=True)[:3]
        B_T = sum(g.rank[v][0] for v in T)
        loss = c+a-B_T
        assert loss >= 0
        target = a-r-loss
        if target <= 0:
            continue
        md = sum(g.rank[v][0]>d for v in T)
        assert md == 3 or sum(g.rank[v][0]>b for v in T) == 2
        H = edges[:2 if md==3 else 1]
        credits = g.credits(H)
        earned = sum(credits.get(v,0) for v in R)-cost(g.E,H)
        assert earned>=target, (g.E,T,R,H,earned,target)
        witness += earned
    assert opt_gain >= witness >= g.B-C-rsum
    assert 2*z['packing_bound'] <= g.B+C+rsum
    assert z['matching_bound']<=C+bsum
    assert 2*z['packing_bound'] <= 3*C-bsum
    assert 3*z['cost'] <= 4*C
    assert g.feasible(z['indices'])


def extra_packing_checks():
    rng = Random(49113)
    for case in range(1000):
        n = rng.randint(3,11)
        opts = {}
        for _ in range(26):
            mask = sum(1<<v for v in rng.sample(range(n),rng.choice((1,2,3))))
            weight = (rng.choice([1,1,2,3,4,6,8,11,13,16,10**12])
                      if case%2 else rng.randint(1,50))
            opts[mask] = (weight,())
        alg = four_exchange(n,opts)
        assert sum(mask.bit_count() for mask in alg)==sum(alg).bit_count()
        assert 2*sum(opts[mask][0] for mask in alg)>=exact_packing(opts,n)
    print('Independent weighted packing checks: 1000',flush=True)


def main():
    extra_packing_checks()
    count = 0
    for ws in product((None,0,1,2),repeat=6):
        E = [(u,v,w) for (u,v),w in zip(combinations(range(4),2),ws) if w!=None]
        groups = join([frozenset([v]) for v in range(4)],E,range(len(E)))
        for k in (2,3,4):
            if min(map(len,groups))>=k:
                check(Instance(4,E,k))
                count += 1
    print("Feasible four-vertex instances:",count,flush=True)
    rng = Random(437)
    for test in range(3000):
        n = rng.randint(3,9)
        pairs = {(rng.randrange(v),v) for v in range(1,n)}
        pairs.update(rng.sample(list(combinations(range(n),2)),rng.randrange(min(5,n*(n-1)//2+1))))
        pool = rng.choice([[0,0,1,5,7,15,35,80],[0,1,2,3,3,4,5],list(range(30))])
        E = [(u,v,rng.choice(pool)) for u,v in sorted(pairs)]
        rng.shuffle(E)
        if test%2:
            g = Instance(n,E,rng.randint(2,n))
        else:
            sets = [frozenset(rng.sample(range(n),rng.randint(1,n)))
                    for _ in range(rng.randint(1,n))]
            g = Instance(n,E,big=lambda s:any(q<=s for q in sets))
        check(g)
    print("Seeded random instances: 3000",flush=True)
    print('All checks passed.')


if __name__=='__main__':
    main()

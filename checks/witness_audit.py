"""Check the three witness cases and the matching reduction independently.
Python 3.10+, NetworkX 3. Run with assertions enabled.
"""
from collections import Counter
from itertools import combinations
from random import Random
from forest43 import Instance, cost


def components(n, E, ids):
    adj = [set() for _ in range(n)]
    for i in ids:
        u,v,_ = E[i]
        adj[u].add(v)
        adj[v].add(u)
    remaining = set(range(n))
    while remaining:
        x = remaining.pop()
        todo = [x]
        seen = {x}
        while todo:
            y = todo.pop()
            new = adj[y] & remaining
            remaining -= new
            seen.update(new)
            todo.extend(new)
        yield frozenset(seen)


def direct_layers(g):
    values = sorted({0} | {c for _,_,c in g.E})
    return [(s,e-s,[S for S in components(g.n,g.E,[i for i,f in enumerate(g.E)
                    if f[2]<=s]) if not g.big(S)]) for s,e in zip(values,values[1:])]


def match_objective(g,levels):
    # List both oriented marks from the definition and minimize by enumeration.
    # This check uses neither the auxiliary graph nor its matching solver.
    options = []
    for i,(u,v,w) in enumerate(g.E):
        if g.pos[u]>g.pos[v]:
            u,v = v,u
        for s,dt,parts in levels:
            left = next((S for S in parts if u in S),None)
            right = next((S for S in parts if v in S),None)
            if left and right and left!=right and g.big(left|right):
                marks = {(t,S) for t,_,blocks in levels for S in blocks
                         if v in S or (t>=s and u in S)}
                options.append((w,marks))
                break
    prices = {(t,S):dt for t,dt,blocks in levels for S in blocks}
    best = sum(prices.values())
    for mask in range(1,1<<len(options)):
        value = 0
        union = set()
        for i,(w,marks) in enumerate(options):
            if mask & (1<<i):
                value += w
                union.update(marks)
        value += sum(w for pair,w in prices.items() if pair not in union)
        best = min(value,best)
    return best


def audit(g,F,counts):
    levels = direct_layers(g)
    for t in {0} | {e[2] for e in g.E}:
        for S in components(g.n,g.E,[i for i,e in enumerate(g.E) if e[2]<=t]):
            indices = [g.pos[v] for v in S]
            assert max(indices)-min(indices)+1 == len(S)
    life = [sum(dt for _,dt,parts in levels if any(min(S)==v for S in parts))
            for v in range(g.n)]
    assert list(zip(life,range(g.n)))==g.rank
    msum = 0
    for T in components(g.n,g.E,F):
        assert g.big(T)
        ids = sorted([i for i in F if g.E[i][0] in T],key=lambda i:-g.E[i][2])
        a,b,d = ([g.E[i][2] for i in ids]+[0,0,0])[:3]
        c = cost(g.E,ids)
        msum += c+b
        R = set(sorted(T,key=g.rank.__getitem__,reverse=True)[:3])
        if sum(life[v]>d for v in T)==3:
            branch,H = 'two edges',ids[:2]
        elif sum(life[v]>b for v in T)==2:
            branch,H = 'one edge',ids[:1]
        else:
            branch,H = 'empty',[]
        counts[branch] += 1
        missed = 0
        credits = Counter()
        for t,dt,parts in levels:
            reps = {min(S) for S in parts}
            marked = set()
            augmented = list(H)+[i for i,f in enumerate(g.E) if f[2]<=t]
            for U in components(g.n,g.E,augmented):
                local = U & reps
                if not g.big(U):
                    local = local-{min(local,key=g.rank.__getitem__)}
                marked.update(local)
            for v in marked:
                credits[v]+=dt
            count = len((reps&T)-(marked&R))
            j = sum(g.E[i][2]>t for i in ids[2:])
            if branch=='two edges':
                assert count <= (2*j if t<d else 0)
            if branch=='one edge':
                assert count <= (1+2*j if t<b else 0)
            missed += count*dt
        assert dict(credits)==dict(g.credits(H))
        assert cost(g.E,H)+missed<=c+(c-a-b)
    _,bound = g.matching()
    assert bound==match_objective(g,levels) and bound<=msum


def main():
    rng = Random(4333)
    counts = Counter()
    for j in range(5000):
        n = rng.randint(3,10)
        # Randomly cut a tree, then make each component feasible by choosing
        # an inclusion certificate inside it. No optimality is assumed.
        pairs = [(rng.randrange(i),i) for i in range(1,n)]
        extra = sorted(set(combinations(range(n),2))-set(pairs))
        rng.shuffle(extra)
        pairs.extend(extra[:rng.randint(0,4)])
        W = rng.choice([[0,0,1,2,3,5],[1,2,4,8,16,32,64],list(range(20))])
        order = list(range(n))
        rng.shuffle(order)
        E = [(order[u],order[v],rng.choice(W)) for u,v in pairs]
        F = [i for i in range(n-1) if rng.random()<0.76]
        goals = []
        for T in components(n,E,F):
            goals.append(frozenset(rng.sample(sorted(T),rng.randint(1,len(T)))))
        g = Instance(n,E,big=lambda S:any(A<=S for A in goals))
        audit(g,F,counts)
    print('Comparison forests and direct matching objective checks: 5000')
    print('Tree witnesses:',dict(counts))
    print('All checks passed.')


if __name__=='__main__':
    main()

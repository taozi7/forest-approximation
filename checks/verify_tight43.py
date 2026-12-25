"""Check the 8-vertex family and every possible positive-profit purchase plan.
Run with Python 3.10+ and NetworkX 3.
"""
import itertools
from random import Random
from forest43 import Instance, cost


def create_graph(L):
    assert isinstance(L, int) and L >= 40
    base = [(0,1,1), (1,2,2), (2,3,3)]
    spokes = [(0,4+i,L+i) for i in range(4)]
    outer = [(4+i,5+i,L+10+i) for i in range(3)]
    return base + spokes + outer


def exact_cost(edges):
    # Check all 1024 subsets by a separate connectivity routine.
    best = sum(w for _,_,w in edges)
    for present in itertools.product((0,1),repeat=len(edges)):
        adj = [set() for _ in range(8)]
        total = 0
        for bit,(u,v,w) in zip(present,edges):
            if bit:
                adj[u].add(v)
                adj[v].add(u)
                total += w
        left = set(range(8))
        while left:
            root = left.pop()
            stack = [root]
            size = 0
            while stack:
                u = stack.pop()
                size += 1
                new = adj[u] & left
                left.difference_update(new)
                stack.extend(new)
            if size < 4:
                break
        else:
            best = min(best,total)
    return best


def main():
    rng = Random(4308)
    print("L    relabelings   OPT   packing   matching   ratio")
    for L in [40,100,1000,10**4,10**6]:
        original = create_graph(L)
        opt = exact_cost(original)
        assert opt == 3*L + 39
        p = list(range(8))
        for _ in range(50):
            edges = [(p[u],p[v],w) for u,v,w in original]
            rng.shuffle(edges)
            g = Instance(8,edges,4)
            a = g.solve(details=True)
            assert a['matching'] == a['packing'] == 4*L+12
            assert cost(edges,a['indices']) == 4*L+12
            assert a['base'] == 4*L+15
            lower4 = a['matching_bound']+2*a['packing_bound']
            assert 12*L+36 <= lower4 <= 12*L+45
            tree = [i for i,e in enumerate(edges) if e[2] < L+10]
            assert a['matching_indices'] == a['packing_indices'] == tree
            if _ == 0:
                for mask in range(1<<len(tree)):
                    ids = [e for j,e in enumerate(tree) if (mask>>j)&1]
                    assert g.complete(ids)==tree
            # Check the extended rule before deleting dominated candidates.
            # For arbitrary H the best <=3 claims are its three largest
            # credits. With at most two edges we also allow all claims.
            outer = [i for i,e in enumerate(edges) if e[2] >= L+10]
            for mask in range(1,1<<len(edges)):
                if not any(mask & (1<<i) for i in outer):
                    continue
                H = [i for i in range(len(edges)) if mask & (1<<i)]
                marks = g.credits(H)
                credit = sum(sorted(marks.values(),reverse=True)[:3])
                assert credit < cost(edges,H)
                if len(H) <= 2:
                    assert sum(marks.values()) < cost(edges,H)
            all_outer = g.credits(outer)
            assert sum(all_outer[p[4+i]] for i in range(4))-cost(edges,outer)==L-27
            assert cost(edges,g.complete(outer)) == opt
            rng.shuffle(p)
        print(L,50,opt,a['packing'],a['matching'],f"{a['cost']/opt:.9f}")


if __name__ == '__main__':
    main()

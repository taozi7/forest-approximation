"""Reference implementation for forests with downward-monotone demands.

Python >= 3.10, NetworkX >= 3. Vertices are 0,...,n-1, each edge (u,v,w)
has a nonnegative integer cost. Indices in the answer refer to input edges.
Use solve(n, edges, k) or solve(n, edges, big=predicate_on_frozensets).
The predicate must be upward-closed. The code favors clarity over speed.
"""
from itertools import combinations
from collections import defaultdict
import networkx as nx


def join(parts, E, ids):
    p = parts.copy()
    for i in ids:
        u, v, _ = E[i]
        left, right = p[u], p[v]
        if left != right:
            both = left | right
            for z in both:
                p[z] = both
    return p


def cost(E, ids):
    return sum(E[i][2] for i in ids)


def four_exchange(n, options):
    """Squared-weight local search. Each mask is a subset of at most 3 vertices.
    options[mask] = (profit, bundle of edge indices). Returns a list of masks.
    """
    weight = {r:z[0] for r,z in options.items()}
    items = sorted(weight, key=lambda r:(-weight[r],r))
    sq = {r:w*w for r,w in weight.items()}
    A, used = set(), 0
    for r in items:
        if not (r & used):
            A.add(r)
            used |= r
    if not A:
        return []
    scale = (10**6 * n)**2
    while True:
        cutoff = max(sq[r] for r in A)
        others = [r for r in items if r not in A]
        neighbors = {r:{a for a in A if a & r} for r in others}

        def move(start, mask, gain, removed, added):
            for j in range(start,len(others)):
                r = others[j]
                if r & mask:
                    continue
                new = neighbors[r] - removed
                gain2 = gain + sq[r] - sum(sq[a] for a in new)
                if gain2*scale > cutoff:
                    return (removed | new, added+[r])
                if len(added) < 3:
                    found = move(j+1, mask|r, gain2, removed|new, added+[r])
                    if found:
                        return found
            return None
        change = move(0,0,0,set(),[])
        if change is None:
            return sorted(A)
        A.difference_update(change[0])
        A.update(change[1])


def matching_plan(width, parent, actions):
    """Optimize the union of ancestor paths with two starting nodes per action.
    actions[(x,y)] = (cost, original edge index). Scale costs by two.
    """
    G = nx.Graph()
    B = sum(width.values())
    bonus = 2*B+1
    def add(u,v,cost2,req=1):
        G.add_edge(u,v,weight=req*bonus-cost2)
    for x,w in width.items():
        add(2*x,2*x+1,2*w)
        if x in parent:
            add(2*x+1,2*parent[x],0)
    ports = {}
    for j,((x,y),(w,i)) in enumerate(actions.items()):
        p = 2*len(width)+4*j
        ports[p] = i
        add(p,p+1,0,2)
        for h,s in enumerate((x,y)):
            add(p+h,2*s,w,2)
            add(p+h,p+2+h,w)
    matching = nx.max_weight_matching(G)
    mate = {u:v for e in matching for u,v in (e,e[::-1])}
    assert all(2*x in mate for x in width)
    assert all(p in mate and p+1 in mate for p in ports)
    ids = [i for p,i in ports.items() if mate[p] != p+1]
    uncovered = sum(w for x,w in width.items() if mate[2*x] == 2*x+1)
    return ids,uncovered


class Instance:
    def __init__(self, n, edges, k=None, *, big=None):
        self.n, self.E = n, list(edges)
        if n < 1 or any(not(0<=u<n and 0<=v<n and type(w) is int and w>=0)
                        for u,v,w in self.E):
            raise ValueError("invalid graph or costs")
        if big is None:
            if k is None or not 1<=k<=n:
                raise ValueError("require 1 <= k <= n or a big predicate")
            big = lambda s: len(s) >= k
        self.big = big
        self.initial = [frozenset([v]) for v in range(n)]
        self.order = sorted(range(len(self.E)),key=lambda i:self.E[i][2])
        self.positive = [i for i in self.order if self.E[i][2] > 0]
        if not self.feasible(self.order):
            raise ValueError("infeasible instance")
        ts = sorted({0} | {w for _,_,w in self.E})
        # The 'rows' lists give an ordering with contiguous threshold blocks.
        p = self.initial.copy()
        rows = {a:list(a) for a in p}
        life = [0]*n
        self.layers, self.width, self.parent = [],{},{}
        prev = {}
        for t,end in zip(ts,ts[1:]):
            for i in self.order:
                u,v,w = self.E[i]
                if w != t or p[u] == p[v]:
                    continue
                a,b = p[u],p[v]
                rows[a|b] = rows.pop(a)+rows.pop(b)
                p = join(p,self.E,[i])
            nodes = {}
            for a in sorted(rows,key=min):
                if not big(a):
                    nodes[a] = len(self.width)
                    self.width[nodes[a]] = end-t
                    life[min(a)] += end-t
            for a,x in prev.items():
                b = p[min(a)]
                if b in nodes:
                    self.parent[x] = nodes[b]
            self.layers.append((t,end-t,p,nodes))
            prev = nodes
        self.B = sum(life)
        assert self.B == sum(self.width.values())
        self.rank = [(life[v],v) for v in range(n)]
        # Complete the interval order at the last threshold. Its components
        # are all large, so it needs no layer nodes.
        for i in self.order:
            u,v,w = self.E[i]
            if w == ts[-1] and p[u] != p[v]:
                a,b = p[u],p[v]
                rows[a|b] = rows.pop(a)+rows.pop(b)
                p = join(p,self.E,[i])
        self.pos = {v:j for j,v in enumerate(z for seq in rows.values() for z in seq)}

    def feasible(self, ids):
        return all(self.big(a) for a in set(join(self.initial,self.E,ids)))

    def complete(self, ids):
        # Prebuy the union as a forest, skipping cycle edges. Then augment.
        p, solution = self.initial.copy(), []
        for i in sorted(set(ids)):
            u,v,_ = self.E[i]
            if p[u] != p[v]:
                p = join(p,self.E,[i])
                solution.append(i)
        for i in self.order:
            u,v,_ = self.E[i]
            if p[u] != p[v] and not (self.big(p[u]) and self.big(p[v])):
                p = join(p,self.E,[i])
                solution.append(i)
        assert self.feasible(solution)
        return sorted(solution)

    def matching(self):
        actions = {}
        for i in self.positive:
            u,v,w = self.E[i]
            if self.pos[u] > self.pos[v]:
                u,v = v,u
            for t,_,p,nodes in self.layers:
                a,b = p[u],p[v]
                if a==b or a not in nodes or b not in nodes:
                    break
                if self.big(a|b):
                    # Right-hand endpoint v starts at time 0; u starts at t.
                    _,_,p0,nodes0 = self.layers[0]
                    key = (nodes0[p0[v]], nodes[a])
                    actions[key] = min(actions.get(key,(w,i)), (w,i))
                    break
        ids, unpaid = matching_plan(self.width,self.parent,actions)
        cert = unpaid + cost(self.E,ids)
        chosen = self.complete(ids)
        assert cost(self.E,chosen) <= cert
        return chosen,cert

    def credits(self, H):
        mark = defaultdict(int)
        for _,dt,p,nodes in self.layers:
            new = join(p,self.E,H)
            touched = {p[v] for i in H for v in self.E[i][:2]}
            groups = defaultdict(list)
            for a in touched:
                if a in nodes:
                    groups[new[min(a)]].append(min(a))
            for merged,reps in groups.items():
                if not self.big(merged):
                    reps.remove(min(reps,key=lambda v:self.rank[v]))
                for v in reps:
                    mark[v] += dt
        return mark

    def bundles(self):
        options = {}
        for j in (1,2):
            for H in combinations(self.positive,j):
                mark = self.credits(H)
                price = cost(self.E,H)
                for size in range(1, min(3,len(mark))+1):
                    for R in combinations(sorted(mark),size):
                        gain = sum(mark[v] for v in R)-price
                        key = sum(1<<v for v in R)
                        if gain > options.get(key,(0,None))[0]:
                            options[key] = (gain,H)
        return options

    def solve(self, *, details=False):
        M,cm = self.matching()
        opts = self.bundles()
        selected = four_exchange(self.n,opts)
        assert sum(r.bit_count() for r in selected) == sum(selected,0).bit_count()
        saved = sum(opts[r][0] for r in selected)
        ids = {i for r in selected for i in opts[r][1]}
        P = self.complete(ids)
        cp = self.B-saved
        pm,mm = cost(self.E,P),cost(self.E,M)
        assert pm <= cp
        ans = dict(cost=min(pm,mm),indices=P if pm<=mm else M,packing=pm,
                   packing_indices=P,matching_indices=M,
                   matching=mm,packing_bound=cp,matching_bound=cm,base=self.B)
        if details:
            ans.update(options=opts,selected=selected)
        return ans


def solve(n, edges, k=None, *, big=None):
    return Instance(n,edges,k,big=big).solve()


if __name__ == '__main__':
    example = [(0,1,0),(2,3,0),(4,5,0),(6,7,0),(1,2,100),(3,4,99),(5,6,100)]
    print(solve(8,example,3))

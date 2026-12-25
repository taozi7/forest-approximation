"""Four labelled vertices, all upward-closed feasibility predicates, all
absent/zero/one/two edge states, every feasible comparison forest.
Independent enumeration of forests by edge masks and bitset reachability.
Use python all_predicates.py [number_of_workers]. Assertions must be enabled.
"""
from itertools import combinations, product
from multiprocessing import Pool
import sys
from forest43 import Instance


def families():
    # Bit s indicates whether the subset with bitmask s is feasible.
    for word in range(1 << 14):
        family = (word << 1) | (1 << 15)  # empty false, whole set true
        if all(family & (1 << (s|bit))
               for s in range(1,15) if family & (1 << s)
               for bit in (1,2,4,8)):
            yield family


def forest_record(E,ids):
    blocks = [1,2,4,8]
    for i in ids:
        u,v,_ = E[i]
        a = next(s for s in blocks if s&(1<<u))
        b = next(s for s in blocks if s&(1<<v))
        if a==b:
            return None
        blocks.remove(a)
        blocks.remove(b)
        blocks.append(a|b)
    required = sum(1<<s for s in blocks)
    C = sum(E[i][2] for i in ids)
    D = 0
    for s in blocks:
        weights = [E[i][2] for i in ids if s & (1<<E[i][0])]
        D += sorted(weights+[0,0],reverse=True)[1]
    return required,C,D


FAMILIES = tuple(families())
assert len(FAMILIES)==166
TO_MASK = {frozenset(i for i in range(4) if s&(1<<i)):s for s in range(1,16)}


def check_graph(state):
    edges = [(u,v,w) for (u,v),w in zip(combinations(range(4),2),state)
             if w is not None]
    comparisons = [row for size in range(4)
                   for ids in combinations(range(len(edges)),size)
                   if (row:=forest_record(edges,ids)) is not None]
    feasible = infeasible = pairs = 0
    for family in FAMILIES:
        def big(S):
            return bool(family & (1<<TO_MASK[S]))
        rows = [(C,D) for required,C,D in comparisons
                if family & required == required]
        try:
            g = Instance(4,edges,big=big)
        except ValueError as error:
            assert str(error) == "infeasible instance" and not rows
            infeasible += 1
            continue
        assert rows
        result = g.solve()
        for name in ('matching','packing'):
            out = forest_record(edges,result[name+'_indices'])
            assert out and out[0]&family == out[0] and out[1]==result[name]
            assert out[1] <= result[name+'_bound']
        assert result['cost'] == min(result['packing'],result['matching'])
        out = forest_record(edges,result['indices'])
        assert out and out[0]&family == out[0] and out[1]==result['cost']
        for C,D in rows:
            assert result['matching_bound'] <= C+D, (state,family,result)
            assert 2*result['packing_bound'] <= 3*C-D, (state,family,result)
            assert 3*result['cost'] <= 4*C
        feasible += 1
        pairs += len(rows)
    return feasible,pairs,infeasible


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 1
    states = product((None,0,1,2),repeat=6)
    with Pool(workers) as pool:
        totals = list(pool.imap(check_graph,states,chunksize=8))
    print('Edge assignments:',len(totals))
    print('Feasibility predicates:',len(FAMILIES))
    print('Feasible instances:',sum(row[0] for row in totals))
    print('Infeasible instances detected:',sum(row[2] for row in totals))
    assert sum(row[0]+row[2] for row in totals) == 4**6*166
    print('Feasible instance/forest pairs:',sum(row[1] for row in totals))
    print('All comparisons passed.')

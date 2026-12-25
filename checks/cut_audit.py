"""Independent checks on two fixed five-vertex graphs. Run python cut_audit.py.

The solver is used only for the reported solution and its choice of interval
order. The audit uses bit masks for vertices and edges. No connectivity,
marking, matching or packing routines are imported from the solver.
"""
from itertools import combinations
from forest43 import Instance

N = 5
V = (1 << N) - 1
SETS = [frozenset(i for i in range(N) if s >> i & 1) for s in range(V + 1)]
BITS = {s: i for i, s in enumerate(SETS)}
GRAPH_A = [(0, 4, 2), (1, 2, 3), (4, 2, 5), (3, 1, 7), (2, 3, 7), (0, 3, 11)]
GRAPH_B = [(0, 1, 0), (0, 1, 2), (2, 3, 0), (1, 2, 2), (0, 3, 2)]


def families():
    # Enumerate nonempty antichains of nonempty masks by their first member.
    upward = {s: sum(1 << t for t in range(1, V+1) if s & t == s)
              for s in range(1, V+1)}

    def extend(choices, family):
        for i, s in enumerate(choices):
            enlarged = family | upward[s]
            yield enlarged
            yield from extend([t for t in choices[i+1:] if s & t != s],
                              enlarged)  # t>s precludes t being a subset of s

    return list(extend(list(range(1, V+1)), 0))


def check(edges, rules):
    m = len(edges)
    prices = [sum(c for i, (_, _, c) in enumerate(edges) if f >> i & 1)
              for f in range(1 << m)]
    cuts = [sum(1 << i for i, (a, b, _) in enumerate(edges)
                if (a in s) != (b in s)) for s in SETS]
    # Closed sets are nonempty sets whose cut misses f. Their minimal
    # members are precisely the components. Test feasibility on ALL cuts.
    need, parts, records = {}, {}, {}
    for f in range(1 << m):
        closed = [s for s in range(1, V+1) if not cuts[s] & f]
        need[f] = sum(1 << s for s in closed)
        blocks = [s for s in closed
                  if not any(t != s and (s & t) == t for t in closed)]
        parts[f] = blocks
        if f.bit_count() == N - len(blocks):
            d = r = 0
            for s in blocks:
                weights = sorted([c for i, (a, _, c) in enumerate(edges)
                                  if f >> i & 1 and a in SETS[s]] + [0, 0],
                                 reverse=True)
                d += weights[1]
                r += sum(weights[2:])
            records[f] = prices[f], d, r

    levels = sorted({0} | {c for _, _, c in edges})
    layers = [(sum(1 << i for i, (_, _, c) in enumerate(edges) if c <= lo),
               hi - lo) for lo, hi in zip(levels, levels[1:])]
    posmask = sum(1 << i for i, (_, _, c) in enumerate(edges) if c)
    purchases = [f for f in range(1, 1 << m)
                 if (f & posmask) == f and f.bit_count() <= 2]

    def objectives(family, pos):
        def large(s):
            return bool((family >> s) & 1)

        small = [[s for s in parts[f] if not large(s)] for f, _ in layers]
        life = [sum(dt for (_, dt), blocks in zip(layers, small)
                    for s in blocks if min(SETS[s]) == v) for v in range(N)]
        base = sum(life)
        actions = []
        for u, v, price in edges:
            if pos[u] > pos[v]:
                u, v = v, u
            for j, blocks in enumerate(small):
                a = next((s for s in blocks if u in SETS[s]), 0)
                b = next((s for s in blocks if v in SETS[s]), 0)
                if a and b and a != b and large(a | b):
                    marks = {(i, s) for i, row in enumerate(small) for s in row
                             if v in SETS[s] or (i >= j and u in SETS[s])}
                    actions.append((price, marks))
                    break
        optimum_m = base
        for count in range(1, len(actions)+1):
            for take in combinations(actions, count):
                covered = set().union(*(nodes for _, nodes in take))
                optimum_m = min(optimum_m, base + sum(c for c, _ in take)
                                - sum(layers[i][1] for i, _ in covered))
        # Reconstruct every positive support using all components of G_t+H.
        gains = {}
        for h in purchases:
            credit = [0] * N
            for (f, dt), blocks in zip(layers, small):
                for component in parts[f | h]:
                    reps = [min(SETS[s]) for s in blocks if component & s]
                    if not large(component):
                        reps.remove(min(reps, key=lambda v: (life[v], v)))
                    for v in reps:
                        credit[v] += dt
            for size in (1, 2, 3):
                for claim in combinations([v for v in range(N) if credit[v]], size):
                    w = sum(credit[v] for v in claim) - prices[h]
                    mask = sum(1 << v for v in claim)
                    if w > gains.get(mask, 0):
                        gains[mask] = w
        # Maximize over disjoint supports using an independent forward DP.
        value = {0: 0}
        for support, profit in gains.items():
            for used, w in list(value.items()):
                if not used & support:
                    value[support | used] = max(value.get(support | used, 0),
                                                w + profit)
        return base, optimum_m, gains, max(value.values())

    feasible = rejected = count = zero = 0
    for family in rules:
        rows = [record for f, record in records.items()
                if family & need[f] == need[f]]
        try:
            g = Instance(N, edges, big=lambda S: bool(family >> BITS[S] & 1))
        except ValueError as exc:
            assert not rows and str(exc) == "infeasible instance"
            rejected += 1
            continue
        assert rows
        z = g.solve(details=True)
        b, um, gains, optimum_w = objectives(family, g.pos)
        assert b == z['base'] and um == z['matching_bound']
        assert gains == {r: w for r, (w, _) in z['options'].items()}
        claimed = 0
        for r in z['selected']:
            assert not (claimed & r)
            claimed |= r
        w = sum(gains[r] for r in z['selected'])
        up = z['packing_bound']
        assert up == b - w and w <= optimum_w <= 2*w
        for name in ('matching', 'packing'):
            ids = z[name + '_indices']
            assert len(set(ids)) == len(ids)
            f = sum(1 << i for i in ids)
            assert f in records and (family & need[f]) == need[f]
            assert prices[f] == z[name] <= z[name + '_bound']
        assert z['cost'] == min(z['matching'], z['packing'])
        for c, d, r in rows:
            assert um <= c+d and optimum_w >= b-c-r
            assert 2*up <= b+c+r <= 3*c-d
            assert um + 2*up <= 4*c and 3*z['cost'] <= 4*c
        zero += min(c for c, _, _ in rows) == 0
        feasible += 1
        count += len(rows)
    return feasible, rejected, count, zero


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rules = families()
    assert len(rules) == len(set(rules)) == 7579
    print("Upward-closed families on five vertices:", len(rules))
    print("Graph  feasible  rejected  comparisons  zero_optimum")
    for name, edges in (('A', GRAPH_A), ('B', GRAPH_B)):
        print(name, *check(edges, rules), flush=True)
    print("All cut, matching, packing and comparison checks passed.")


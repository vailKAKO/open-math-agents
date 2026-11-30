"""Check exact path counts and sharp deletions using homogeneous coordinates and codegrees."""
from collections import Counter
from itertools import combinations
import json


def arithmetic(q):
    if q not in (4, 8):
        return lambda a, b: (a + b) % q, lambda a, b: a * b % q
    polynomial = {4: 0b111, 8: 0b1011}[q]

    def times(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= polynomial
        return result

    return lambda a, b: a ^ b, times


def cycles(graph, keep):
    twice = 0
    for i, j in combinations(keep, 2):
        c = len(graph[i] & graph[j] & keep)
        twice += c * (c - 1) // 2
    assert twice % 2 == 0
    return twice // 2


def check(q):
    plus, times = arithmetic(q)
    pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    n = len(pts)

    def ortho(u, v):
        a, b, c = (times(x, y) for x, y in zip(pts[u], pts[v]))
        return plus(plus(a, b), c) == 0

    adj = [{v for v in range(n) if v != u and ortho(u, v)} for u in range(n)]
    hist = Counter()
    for u in range(n):
        for v in range(n):
            if u == v or v in adj[u]:
                continue
            z, = adj[u] & adj[v]
            count = sum(len(adj[x] & adj[v]) for x in adj[u])
            assert count == q + 1 - ortho(u, u) - (ortho(z, z) or ortho(v, v))
            hist[count] += 1
    assert cycles(adj, set(range(n))) == 0
    record = dict(points=n, ordered_nonedges=sum(hist.values()), distribution=dict(sorted(hist.items())))
    if q in (2, 4, 8):
        u, v = pts.index((1, 1, 0)), pts.index((1, 0, 1))
        pairs = sorted((x, y) for x in adj[u] for y in adj[v] if y in adj[x])
        assert len(pairs) == q - 1 and len({p for xy in pairs for p in xy}) == 2 * (q - 1)
        added = [s.copy() for s in adj]
        added[u].add(v)
        added[v].add(u)
        results = []
        for k in range(q):
            deleted = {x for x, _ in pairs[:k]}
            keep = set(range(n)) - deleted
            result = cycles(added, keep)
            assert len(deleted) == k and {u, v} <= keep and result == q - 1 - k
            results.append(result)
        record['cycles_after_sharp_deletions'] = results
    return record


if __name__ == '__main__':
    print(json.dumps({q: check(q) for q in (2, 3, 4, 5, 7, 8)}, indent=2))

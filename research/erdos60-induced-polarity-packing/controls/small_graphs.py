"""Small exhaustive controls for the three-path packing and its deletion margin."""
from itertools import combinations
from pathlib import Path
import json

def neighborhoods(n, edges):
    a = [set() for _ in range(n)]
    for i, j in edges:
        a[i].add(j)
        a[j].add(i)
    return a

def inspect(a, bound=None):
    n = len(a)
    if any(len(a[u] & a[v]) > 1 for u, v in combinations(range(n), 2)):
        return None
    ctr = dict(pairs=0, deletion_sets=0, attained=0)
    for u in range(n):
        for v in range(n):
            if v == u or v in a[u]:
                continue
            ctr['pairs'] += 1
            paths = {(x, y) for x in a[u] for y in a[v] if y in a[x]}
            eligible = a[u] - a[v]
            unreachable = {x for x in eligible if not a[x] & a[v]}
            pack = {(x, y) for x, y in paths if x in eligible}
            assert len({a for p in pack for a in p}) == 2 * len(pack)
            assert len(a[u]) <= len(pack) + len(unreachable) + 1
            other = set(range(n)) - {u, v}
            for k in range(min(len(other), len(other) if bound is None else bound) + 1):
                for deleted in combinations(other, k):
                    keep = other.difference(deleted)
                    survivors = {(x, y) for x, y in paths if x in keep and y in keep}
                    value = len(a[u]) - len(unreachable) - 1 - k
                    assert len(survivors) >= value
                    ctr['deletion_sets'] += 1
                    ctr['attained'] += int(value > 0 and len(survivors) == value)
    return ctr

def main():
    total = dict(graphs=0, c4free=0, pairs=0, deletion_sets=0, attained=0)
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for b in range(1 << len(edges)):
            total['graphs'] += 1
            graph = neighborhoods(n, (e for i, e in enumerate(edges) if b >> i & 1))
            result = inspect(graph)
            if result is not None:
                total['c4free'] += 1
                for key, value in result.items():
                    total[key] += value
    vertices = list(combinations(range(5), 2))
    petersen = neighborhoods(10, ((i, j) for i, j in combinations(range(10), 2) if set(vertices[i]).isdisjoint(vertices[j])))
    named = {'Petersen': inspect(petersen)}
    assert len(petersen[0]) == 3
    bow = neighborhoods(5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)])
    bow_paths = sorted((x,y) for x in bow[1] for y in bow[3] if y in bow[x])
    assert bow_paths == [(0,4),(2,0)]
    c5 = neighborhoods(5, [(i,(i+1)%5) for i in range(5)])
    assert [(x,y) for x in c5[0] for y in c5[2] if y in c5[x]] == [(4,3)]
    edge_deleted = neighborhoods(5, [(i,i+1) for i in range(4)])
    assert not any(y in edge_deleted[x] for x in edge_deleted[0] for y in edge_deleted[4])
    print(json.dumps(dict(exhaustive=total, named=named, friendship_paths=bow_paths, five_cycle_paths=[[4,3]],removed_edge_paths=[]), indent=2))

if __name__ == '__main__':
    main()

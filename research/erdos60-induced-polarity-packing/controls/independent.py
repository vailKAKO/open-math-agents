"""Independent finite checks using simple-path searches, cycle orbits and projective-vector orbits."""
from collections import Counter
from itertools import combinations, permutations, product
import json


def graph(vertices, edges):
    incident = {v: set() for v in vertices}
    for a, b in edges:
        assert a != b
        incident[a].add(b)
        incident[b].add(a)
    return incident


def paths(g, u, v):
    # Enumerate simple paths in the stated direction. The Lean three-edge walk has
    # four different vertices at distinct nonadjacent endpoints in a loopless graph.
    return {(x, y) for x in g[u] - {v} for y in g[x] - {u, v} if v in g[y]}


def induced(g, deleted):
    return {v: near - deleted for v, near in g.items() if v not in deleted}


def powerset(vertices, cap=None):
    values = sorted(vertices)
    for n in range(len(values) + 1 if cap is None else min(cap, len(values)) + 1):
        yield from map(set, combinations(values, n))


def charge(pack, deleted):
    first_deleted = [x if x in deleted else y for x, y in pack if {x, y} & deleted]
    assert set(first_deleted) <= deleted and len(first_deleted) == len(set(first_deleted))
    return len(first_deleted)


def edge_added(g, u, v):
    g = {a: ns.copy() for a, ns in g.items()}
    g[u].add(v)
    g[v].add(u)
    return g


def cycles(g):
    # Least vertex first and the smaller adjacent cycle vertex second fix a unique
    # representative of each dihedral orbit. Chords in the ambient graph are immaterial.
    return {(a,b,c,d) for a in g for b in g[a] if a < b for c in g[b] if a < c
            for d in g[c] & g[a] if b < d and c != d}


def graph_boundaries():
    c5 = graph(range(5), [(i, (i+1)%5) for i in range(5)])
    assert paths(c5, 0, 2) == {(4,3)}
    cut = {i: vs.copy() for i, vs in c5.items()}
    cut[0].remove(4)
    cut[4].remove(0)
    assert not paths(cut,0,4) and cycles(c5) == set()

    friendship = graph(range(5), [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)])
    both = paths(friendship,1,3)
    assert both == {(0,4),(2,0)}
    assert len({x for x,_ in both}) == len({y for _,y in both}) == 2
    assert not paths(induced(friendship,{0}),1,3)
    pack = {(x,y) for x,y in both if x not in friendship[3]}
    assert pack == {(2,0)} and charge(pack, {0}) == 1
    assert len(cycles(edge_added(friendship,1,3))) == 2

    outer = [(i,(i+1)%5) for i in range(5)]
    inner = [(5+i,5+(i+2)%5) for i in range(5)]
    spokes = [(i,i+5) for i in range(5)]
    petersen = graph(range(10), outer+inner+spokes)
    assert not cycles(petersen)
    totals = Counter()
    for u, v in permutations(petersen,2):
        if v in petersen[u]:
            continue
        assert len(petersen[u]) == 3 and len(petersen[u]&petersen[v]) == 1
        whole = paths(petersen,u,v)
        assert len(whole) == 2
        assert {x for x,_ in whole}.isdisjoint(y for _,y in whole)
        totals['ordered_nonedges'] += 1
        for d in powerset(petersen.keys()-{u,v}):
            surviving = paths(induced(petersen,d),u,v)
            assert len(whole) == len(surviving) + charge(whole,d)
            assert len(surviving) >= max(0,2-len(d))
            totals['deletions'] += 1
    assert totals == {'ordered_nonedges':60,'deletions':15360}

    path4 = graph(range(4),[(0,1),(1,2),(2,3)])
    closed = edge_added(path4,0,3)
    dense = graph(range(4),combinations(range(4),2))
    assert len(paths(path4,0,3)) == len(cycles(closed)) == 1 and len(cycles(dense)) == 3
    return {'C5_ordered_0_to_2':sorted(paths(c5,0,2)), 'C5_minus_edge_0_to_4':sorted(paths(cut,0,4)),
            'friendship_all':sorted(both), 'friendship_packing':sorted(pack),'deleted_vertex':0,
            'Petersen':dict(totals),'unlabelled_cycles_on_same_four_vertices':{'closed_path':1,'complete_graph':3}}


def tables(q):
    # For the two quadratic fields, base-p digits encode a+b*t. Over GF(4), t²=t+1.
    # Over GF(9), t²=-1. Multiplication is by coefficient expansion.
    p = {2:2,3:3,4:2,9:3}[q]
    def add(a,b):
        return (a%p+b%p)%p + p*((a//p+b//p)%p)
    def mul(a,b):
        const, linear = (1,1) if q==4 else (-1,0)
        a0,a1,b0,b1 = a%p,a//p,b%p,b//p
        return (a0*b0+const*a1*b1)%p + p*((a0*b1+a1*b0+linear*a1*b1)%p)
    add = [[add(a,b) for b in range(q)] for a in range(q)]
    mul = [[mul(a,b) for b in range(q)] for a in range(q)]
    for a,b,c in product(range(q),repeat=3):
        assert mul[a][add[b][c]] == add[mul[a][b]][mul[a][c]]
        assert mul[a][mul[b][c]] == mul[mul[a][b]][c]
        assert add[a][add[b][c]] == add[add[a][b]][c]
    for a in range(1,q):
        assert sorted(mul[a]) == list(range(q))
    return add,mul


def plane(q):
    add,mul = tables(q)
    vectors = set(product(range(q),repeat=3)) - {(0,0,0)}
    reps = []
    index = {}
    while vectors:
        point = min(vectors)
        orbit = {tuple(mul[t][v] for v in point) for t in range(1,q)}
        assert len(orbit)==q-1 and orbit <= vectors
        vectors -= orbit
        for w in orbit:
            index[w] = len(reps)
        reps.append(point)
    def orthogonal(a,b):
        value = 0
        for x,y in zip(a,b):
            value = add[value][mul[x][y]]
        return value==0
    lines = [{j for j,b in enumerate(reps) if orthogonal(a,b)} for a in reps]
    g = {a:L-{a} for a,L in enumerate(lines)}
    absolute = {i for i,L in enumerate(lines) if i in L}
    assert len(g)==q*q+q+1 and all(len(L)==q+1 for L in lines)
    assert all(len(g[a]) == q+1-int(a in absolute) for a in g)
    return g, absolute, index


def split_graph(g, removed, S, T):
    old = induced(g,{removed})
    low,high = -2,-1
    full = {v:near.copy() for v,near in old.items()}
    full[low],full[high] = S|{high},T|{low}
    for v in S:
        full[v].add(low)
    for v in T:
        full[v].add(high)
    return full


def split_tests(q,g,removed,all_sets):
    old=induced(g,{removed})
    V=set(old)
    masks=list(powerset(V)) if all_sets else [set(),V,set(g[removed]),V-g[removed],
                                                set(sorted(V)[::2]),set(sorted(V)[1::3])]
    pred={(u,v):paths(old,u,v) for u,v in permutations(old,2) if v not in old[u]}
    minimum=min(map(len,pred.values()))
    assert minimum >= q-2
    checked=tight=0
    for S,T in product(masks,repeat=2):
        target=split_graph(g,removed,S,T)
        for (u,v),base in pred.items():
            actual=paths(target,u,v)
            assert {(x,y) for x,y in actual if x>=0 and y>=0} == base
            assert len(actual) >= q-2
            tight += (len(actual)==q-2)
            checked+=1
    complete_neighborhoods=split_graph(g,removed,V,V)
    assert cycles(complete_neighborhoods)
    return {'removed':removed,'S_T_choices':len(masks)**2,'ordered_pair_checks':checked,
            'unlabelled_cycles_with_S_T_both_full':len(cycles(complete_neighborhoods)),
            'all_S_T':all_sets,'minimum_with_S_T_empty':minimum,'attainments_over_checked_cases':tight}


def field_boundaries(q):
    g,absolute,index=plane(q)
    hist=Counter()
    for u,v in permutations(g,2):
        common=g[u]&g[v]
        assert len(common) <= 1
        if v in g[u]:
            assert bool(common) == (u not in absolute and v not in absolute)
            continue
        z,=common
        whole=paths(g,u,v)
        assert len(whole) + (u in absolute) + (z in absolute or v in absolute) == q+1
        assert (len(whole)==q-1) == ({u,v} <= absolute)
        hist[len(whole)] += 1
    result={'points':len(g),'degrees':dict(sorted(Counter(map(len,g.values())).items())),
            'ordered_nonedge_paths':dict(sorted(hist.items()))}
    if q in (2,4):
        u,v=index[(1,1,0)],index[(1,0,1)]
        assert u!=v and v not in g[u] and {u,v} <= absolute and not cycles(g)
        whole=sorted(paths(g,u,v))
        assert len(whole)==q-1 and len({w for pair in whole for w in pair})==2*(q-1)
        equality=[]
        for k in range(q):
            d={x for x,_ in whole[:k]}
            assert len(d)==k and not {u,v}&d
            keep=induced(g,d)
            assert len(paths(keep,u,v))==len(cycles(edge_added(keep,u,v)))==q-1-k
            equality.append({'k':k,'D':sorted(d),'paths_and_unlabelled_cycles':q-1-k})
        choices=0
        for d in powerset(g.keys()-{u,v},cap=None if q==2 else q-1):
            survivor=paths(induced(g,d),u,v)
            assert len(survivor)+charge(whole,d)==len(whole)
            assert len(survivor)>=max(0,q-1-len(d))
            choices+=1
        outside=next(z for z in g if z not in {u,v} and all(z not in pair for pair in whole))
        assert len(paths(induced(g,{outside}),u,v))==q-1
        result.update(fixed_pair=[u,v],sharp=equality,distinct_D_checked=choices,
                      deletion_preserving_all={'D':[outside],'paths':q-1},
                      split=split_tests(q,g,whole[0][0],q==2))
        assert result['split']['minimum_with_S_T_empty']==q-2
        if q==4:
            same=set(whole[0])
            mixed={whole[0][0],whole[1][1]}
            assert len(same)==len(mixed)==2
            assert len(paths(induced(g,same),u,v))==2 and charge(whole,same)==1
            assert len(paths(induced(g,mixed),u,v))==1 and charge(whole,mixed)==2
            result['same_path_and_mixed_charges']=[
                {'D':sorted(d),'lost_paths':charge(whole,d)} for d in (same,mixed)]
    if q==3:
        result['split']=split_tests(q,g,next(iter(g)),False)
    return result


if __name__=='__main__':
    print(json.dumps({'graphs':graph_boundaries(),'fields':{q:field_boundaries(q) for q in (2,3,4,9)}},indent=2))

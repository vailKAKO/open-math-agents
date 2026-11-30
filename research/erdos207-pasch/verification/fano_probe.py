"""Small independent diagnostic of the positive binary labels in the proof."""
import itertools
import json

for d in [3, 4]:
    n = 2**d - 1
    points = range(1, n+1)
    blocks = {frozenset((a,b,a^b)) for a,b in itertools.combinations(points,2)}
    assert all(len(B)==3 and all(1<=v<=n for v in B) for B in blocks)
    assert all(sum(a in B and b in B for B in blocks)==1 for a,b in itertools.combinations(points,2))
    E = {frozenset(b) for b in [(1,2,3),(1,4,5),(2,4,6),(3,5,6)]}
    assert E<=blocks and len(E)==4 and len(set.union(*(set(e) for e in E)))==6
    print(json.dumps(dict(dimension=d, n=n, modulus=n%6, blocks=len(blocks), pairs=n*(n-1)//2, subfamily=4, union=6)))

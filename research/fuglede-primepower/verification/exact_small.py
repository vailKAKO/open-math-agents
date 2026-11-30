from itertools import product
from math import gcd
import json

def residues(mask, n):
    return tuple(x for x in range(n) if mask>>x & 1)

def contains_zero(coeffs, cyclo):
    reduced = coeffs[:]
    for i in range(len(reduced)-1,len(cyclo)-2,-1):
        lead=reduced[i]
        for j,co in enumerate(cyclo):
            reduced[i-len(cyclo)+1+j]-=lead*co
    return not any(reduced)

def test(p, n):
    N=p**n
    if n:
        cyclo=[0]*(N-N//p+1)
        for k in range(p): cyclo[k*(N//p)]=1
    else:
        cyclo=[-1,1]
    sets=[residues(m,N) for m in range(1<<N)]
    zero_orders={}
    buckets={}
    for W in sets:
        buckets.setdefault(len(W),[]).append(W)
        zeros=set()
        for k in range(N):
            c=[0]*N
            for w in W: c[(k*w)%N]+=1
            if contains_zero(c,cyclo): zeros.add(k)
        zero_orders[W]=zeros
    pairs=0
    realized=0
    empty_cases=0
    for K in sets:
        differences={(a-b)%N for a in K for b in K if a!=b}
        orders={N//gcd(k,N) for k in differences}
        S={j for j in range(n) if p**(j+1) in orders}
        assert len(orders)==len(S)
        T=tuple(j for j in range(n) if j not in S)
        C={sum(d*p**j for d,j in zip(ds,T)) for ds in product(range(p),repeat=len(T))}
        assert len(C)==p**len(T) and C
        if not K:
            empty_cases+=1
            continue
        if (p,n,K)==(3,2,(0,3,6)):
            assert C=={0,3,6} and differences=={3,6}
            assert differences <= zero_orders[(0,1,2)]
            assert differences <= zero_orders[(0,1,5)]
        live=0
        for W in buckets[len(K)]:
            if not differences <= zero_orders[W]: continue
            assert len(W)*len(C)==N
            counts=[0]*N
            for w in W:
                for c in C: counts[(w+c)%N]+=1
            assert counts==[1]*N,(p,n,K,W,C,counts)
            pairs+=1
            live+=1
        realized+=bool(live)
        empty_cases+=not live
    return {'p':p,'exponent':n,'N':N,'spectra_checked':len(sets),
            'spectra_with_eligible_W':realized,'spectra_without_eligible_W':empty_cases,
            'eligible_ordered_K_W_pairs':pairs}
results=[test(p,n) for p,n in [(2,0),(2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(7,1)]]
print(json.dumps(results,indent=2))

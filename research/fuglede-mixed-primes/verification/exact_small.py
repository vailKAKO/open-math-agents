"""Use literal cyclic Fourier polynomials with exact integer remainders at each modulus."""
from functools import cache
from itertools import chain, combinations, product
from math import gcd
from pathlib import Path
import json

@cache
def phi(n):
    P=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        g=phi(d); Q=[0]*(len(P)-len(g)+1)
        for i in reversed(range(len(Q))):
            Q[i]=P[i+len(g)-1]
            for j,v in enumerate(g): P[i+j]-=Q[i]*v
        assert not any(P)
        P=Q
    return tuple(P)

@cache
def phase_powers(n):
    g=phi(n)
    def reduce(exp):
        a=[0]*n;a[exp]=1
        for i in range(n-1,len(g)-2,-1):
            c=a[i]
            for j,v in enumerate(g): a[i-len(g)+1+j]-=v*c
        return a[:len(g)-1]
    matrix=[reduce(i) for i in range(n)]
    # At most n powers are summed. B exceeds twice the largest absolute
    # coefficient the sum can have, so these evaluations vanish exactly if
    # all coefficients of the reduced polynomial vanish.
    largest=max(abs(x) for v in matrix for x in v)
    B=2*n*largest+1
    phase=[sum(c*B**i for i,c in enumerate(v)) for v in matrix]
    return [[phase[(k*w)%n] for w in range(n)] for k in range(n)]

@cache
def zeros(n,W):
    tab=phase_powers(n)
    return sum(1<<k for k in range(1,n) if sum(tab[k][w] for w in W)==0)

def differences(n,K):
    return sum(1<<k for k in {(a-b)%n for a in K for b in K if a!=b})

def projected(X,M):
    return tuple(sorted({x%M for x in X}))

def complement(p,e,K,N):
    H=p**e
    K0=projected(K,H)
    orders={H//gcd(H,(a-b)%H) for a in K0 for b in K0 if a!=b}
    T=tuple(j for j in range(e) if p**(j+1) not in orders)
    base={sum(d*p**j for d,j in zip(ds,T)) for ds in product(range(p),repeat=len(T))}
    return tuple(x for x in range(N) if x%H in base)

def test(p,e,qs,bounded_sizes=None):
    base=p**e;N=base
    for q in qs: N*=q
    sizes=bounded_sizes if bounded_sizes is not None else range(1,N+1)
    count=0;spectra=0;proj_collisions=0;realized=0
    for m in sizes:
        if any(m%q==0 for q in qs): continue
        candidates=list(combinations(range(N),m))
        grouped={}
        for W in candidates: grouped.setdefault(zeros(N,W),[]).append(W)
        for K in candidates:
            spectra+=1
            d=differences(N,K)
            C=complement(p,e,K,N)
            has=False
            for z,choices in grouped.items():
                if d & ~z: continue
                for W in choices:
                    has=True
                    K1,W1=K,W
                    M=N
                    for q in qs:
                        M//=q
                        K1,W1=projected(K1,M),projected(W1,M)
                        assert len(K1)==m and len(W1)==m
                        assert not (differences(M,K1)&~zeros(M,W1))
                    reps=[0]*N
                    for a in W:
                        for c in C: reps[(a+c)%N]+=1
                    assert reps==[1]*N,(N,m,K,W,C,reps)
                    count+=1
            collided=len(projected(K,base))<m
            assert not collided or not has
            proj_collisions+=collided
            realized+=has
    return dict(N=N,base=base,removed=qs,bounded_sizes=bounded_sizes,spectra=spectra,
        realized=realized,colliding_projected_spectra_without_tile=proj_collisions,
        eligible_pairs=count)
results=[test(2,1,[3]),test(2,1,[5]),test(2,2,[3]),test(3,1,[5]),test(5,1,[3]),test(2,1,[3,5],[1,2])]
assert not (differences(6,(0,1,2))&~zeros(6,(0,2,4)))
print(json.dumps(results,indent=2))

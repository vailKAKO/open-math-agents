"""Exact finite Fourier and tiling checks for boundaries of full component saturation."""
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path

def trim(c):
    while c and not c[-1]:
        c.pop()
    return c

def divide_monic(a, b):
    r = list(a)
    q = [0] * max(0, len(r) - len(b) + 1)
    assert b[-1] == 1
    while len(r) >= len(b):
        j = len(r) - len(b)
        q[j] = r[-1]
        for i, v in enumerate(b):
            r[j+i] -= q[j] * v
        trim(r)
    return trim(q), r

@lru_cache(None)
def cyclotomic(n):
    c = [-1] + [0] * (n-1) + [1]
    for k in range(1,n):
        if n % k == 0:
            c,r = divide_monic(c,cyclotomic(k))
            assert not r
    return c

def orthogonality(n, sites, frequencies):
    differences = {(x-y) % n for x in frequencies for y in frequencies if x != y}
    for d in differences:
        coeff = [0] * n
        for x in sites:
            coeff[(d*x) % n] += 1
        assert not divide_monic(trim(coeff),cyclotomic(n))[1], (n,d,sites)
    return len(differences)

def positions(n, p, a, K):
    coeff = [int(i in K) for i in range(n)]
    return [j for j in range(a) if not divide_monic(trim(coeff.copy()),cyclotomic(p**(j+1)))[1]]

def fiber_sizes(P,Q,W):
    result = [[w%P for w in W if w%Q==r] for r in range(Q)]
    assert sum(map(len,result)) == len(W)
    assert all(len(set(F))==len(F) for F in result)
    return result

def tiles(n,W,C):
    return Counter((w+c)%n for w in W for c in C) == Counter(range(n))

def main():
    rows={}
    n=108; P=4; Q=27
    for step in [2,6]:
        W=list(range(0,n,step)); W1=[w+1 for w in W]; m=len(W); K=list(range(m))
        S=positions(n,2,2,K)
        assert S == [0]
        E=[0,1]
        rows[str(m)]=dict(order=n,size=m,full_q_power=Q,full_q_power_divides=(m%Q==0),
                           positions=S,digit_spectrum=E,mask_at_one=len(K))
        for label,X in [('even',W),('translate',W1)]:
            direct=orthogonality(n,X,K); swapped=orthogonality(n,K,X)
            F=fiber_sizes(P,Q,X)
            hist=dict(sorted(Counter(len(s) for s in F).items()))
            assert hist==({2:27} if step==2 else {0:18,2:9})
            assert all(len(f) <= len(E) for f in F)
            for f in F:
                orthogonality(P,E,f)
                if step==2:
                    orthogonality(P,f,E)
            rows[str(m)][label]=dict(difference_count=direct,swapped_difference_count=swapped,
                                      count_by_fiber_size=hist)
        if step==2:
            lifted=[z for z in range(n) if z%Q==0 and z%P in {0,1}]
            assert lifted==[0,81] and tiles(n,W,lifted) and tiles(n,W1,lifted)
            rows[str(m)]['common_lifted_complement']=lifted
        else:
            assert m%9==0 and m%27!=0 and m%2==0 and m%4!=0
    n=36; I=tuple(range(12)); G=tuple(range(0,36,3))
    assert 12%4==0
    pair=[orthogonality(n,I,G),orthogonality(n,G,I)]
    all_C=list(combinations(range(36),3))
    assert len(all_C)==comb(36,3)==7140 and 12*3==36
    intervals={C for C in all_C if tiles(n,I,C)}
    cosets={C for C in all_C if tiles(n,G,C)}
    assert intervals and cosets and not intervals.intersection(cosets)
    rows['witness_order']=dict(order=n,size=12,orthogonal_difference_counts=pair,
                              forced_complement_size=3,candidates=len(all_C),
                              interval_complements=len(intervals),subgroup_complements=len(cosets),common=0)
    # Same-q-fiber difference, first CRT coordinate 1, native representative 28.
    d=next(t for t in range(36) if t%9==1 and t%4==0)
    native=Fraction(d,36); unscaled=Fraction(1,9)
    assert d==28 and native==Fraction(7,9) and unscaled!=native
    assert 36//gcd(d,36)==9//gcd(1,9)==9
    rows['CRT_phase']=dict(native_difference=d,CRT=[d%9,d%4],native_exponent=str(native),
                           unscaled_product_exponent=str(unscaled),both_orders=9)
    K=list(range(20)); assert 20%4==0 and 36%20!=0 and positions(36,3,2,K)==[]
    rows['empty_family']=dict(order=36,K_size=20,positions=[],upper_bound_if_site_set_existed=4)
    zeros=[]
    for p,a,q,b,W,K in [(2,0,3,3,list(range(27)),list(range(27))),
                         (2,2,3,0,[0,2],[0,1]),(2,0,3,0,[0],[0])]:
        P,Q=p**a,q**b; S=positions(P*Q,p,a,K)
        assert len(W)%Q==0 and len(W)==len(K)==Q*p**len(S)
        orthogonality(P*Q,W,K)
        assert all(len(f)==p**len(S) for f in fiber_sizes(P,Q,W))
        zeros.append(dict(p=p,a=a,q=q,b=b,n=P*Q,m=len(W),positions=S))
    rows['zero_exponents']=zeros
    return rows

if __name__=='__main__':
    records=main()
    (Path(__file__).resolve().parent/'finite-controls.json').write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(records['witness_order']))

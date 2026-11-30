"""Exact finite tests of the dictionary and inequalities, including negative controls."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm, prod
from functools import lru_cache
from pathlib import Path
import json
import sys

@lru_cache(None)
def factors(n):
    result = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            result[d] = result.get(d,0)+1
            n //= d
        d += 1
    if n > 1:
        result[n] = 1
    return result

def prime(n):
    return n >= 2 and factors(n) == {n:1}

def floor(x):
    return x.numerator // x.denominator

def windows(k,u,t):
    return range(u//k+1,(u+t)//t+1)

def witnessed(k, ints):
    return [(n,p) for n in ints for p in factors(n) if p>k]

def combinatorial():
    a,b,active,all_smooth,saturated = 0,0,0,0,0
    for k in range(2,25):
        for u in range(k,k+51):
            for t in range(1,min(9,k)+1):
                a += 1
                N=u+t
                B=comb(N,t)
                fp=factors(B)
                block=range(u+1,N+1)
                assert list(block)==list(range(u+1,(u+1)+t))
                assert u**t <= B*t**t and B <= N**len(fp)
                for p,v in fp.items():
                    assert any(n%p==0 for n in block) and p**v <= N
                    saturated += p**v == N
                    b += 1
                if not witnessed(k,block):
                    all_smooth += 1
                    assert all(p<=k for p in fp)
                for p in fp:
                    if t<p<=k:
                        js=[n//p for n in block if n%p==0]
                        assert js and all(j in windows(k,u,t) and u//j<p<=N//j for j in js)
                        active += 1
    assert not witnessed(5,range(15,17)) and witnessed(5,range(14,17))==[(14,7)]
    assert witnessed(10,range(21,23))==[(22,11)] and not witnessed(10,range(21,22))
    assert not witnessed(7,[14]) and witnessed(6,[14])==[(14,7)]
    assert witnessed(10,[11])==[(11,11)]
    f=factors(comb(49,2))
    incidences=[(p,j) for p in f if 2<p<=11 for j in windows(11,47,2) if 47<j*p<=49]
    assert f=={2:3,3:1,7:2} and set(incidences)=={(3,16),(7,7)}
    assert [x for x in incidences if gcd(*x)==1]==[(3,16)] and 7**f[7]==49
    return {"blocks":a,"prime_power_bounds":b,"cap_equalities":saturated,"medium_incidences":active,
        "smooth_blocks":all_smooth,"shared_multiplier":{"k":11,"u":47,"t":2,"B":comb(49,2),
        "prime_exponents":f,"incidences":incidences},"lower_only":[5,14,2,14,7],
        "right_only":[10,20,2,22,11],"p_equals_k":[7,13,1,14,7],"first_eligible":[10,10,1,11,11]}

def sieve():
    discrepancies,real_tests,mass_tests,weight_tests=0,0,0,0
    signs=set()
    for u in [*range(0,29),10**40+71]:
        for H in range(0,16):
            for d in range(1,22):
                count=sum(n%d==0 for n in range(u+1,u+H+1))
                err=count-F(H,d)
                assert count==(u+H)//d-u//d and abs(err)<1
                signs.add((err>0)-(err<0))
                discrepancies+=1
    assert signs=={-1,0,1}
    for xx in range(41):
        for hh in range(1,32):
            x,h=F(xx,4),F(hh,5)
            ints=[n for n in range(0,20) if x<n<=x+h]
            assert ints==list(range(floor(x)+1,floor(x+h)+1))
            assert abs(len(ints)-h)<1
            real_tests+=1
    for z in range(1,27):
        S=[d for d in range(1,z+1) if all(v==1 for v in factors(d).values())]
        q=lambda d: F(1,prod(p-1 for p in factors(d)))
        G=sum(map(q,S))
        w={d:(-1)**len(factors(d))*d*sum(q(r) for r in S if r%d==0)/G for d in S}
        Q=sum(w[d]*w[e]/lcm(d,e) for d in S for e in S)
        assert Q==1/G and w[1]==1 and all(abs(y)<=1 for y in w.values())
        pairs=[d*a*a for a in range(1,z+1) for d in S]
        assert set(range(1,z+1))<=set(pairs)
        harmonic=sum(F(1,n) for n in range(1,z+1))
        assert harmonic<=sum(F(1,n) for n in set(pairs))<=sum(F(1,n) for n in pairs)<=2*G
        # A tagged duplicate domain leaves the image intact and changes the nonnegative double sum.
        assert set(pairs+pairs[:1])==set(pairs) and sum(F(1,n) for n in pairs+pairs[:1])>sum(F(1,n) for n in pairs)
        mass_tests+=1
        for u in [0,1,3,11,40,103]:
            for H in [0,1,2,7,17,30]:
                interval=range(u+1,u+H+1)
                square=sum(sum(w[d] for d in S if n%d==0)**2 for n in interval)
                expanded=sum(w[d]*w[e]*((u+H)//lcm(d,e)-u//lcm(d,e)) for d in S for e in S)
                assert square==expanded and abs(square-H/G)<=len(S)**2<=z*z
                assert sum(prime(n) for n in interval)<=sum(n<=z for n in interval)+square
                weight_tests+=1
        if z==3:
            values=[sum(w[d] for d in S if n%d==0)**2 for n in (2,3)]
            clipped=sum(w[d]*w[e]/lcm(d,e) for d in S for e in S if lcm(d,e)<=z)
            assert sum(values)==F(1,5) and Q==F(2,5) and clipped==F(6,25)
    return {"integer_discrepancies":discrepancies,"signed_errors_seen":sorted(signs),
            "rational_real_intervals":real_tests,"squarefree_and_Q_levels":mass_tests,
            "signed_expansions":weight_tests,"small_prime_addback":{"u":1,"H":2,"z":3,
            "primes":[2,3],"coprime_survivors":[],"squared_weight_sum":"1/5","Q":"2/5","lcm_truncated_Q":"6/25"}}

def root_floor(n,d):
    lo,hi=0,1<<((n.bit_length()+d-1)//d)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**d<=n:
            lo=mid
        else:
            hi=mid
    return hi if hi**d==n else lo

def thresholds():
    tested=[]
    for bits in [960,1920]:
        k=2**bits
        with localcontext() as ctx:
            ctx.prec=bits//3+60
            lnk=Decimal(k).ln()
            low,high=F(lnk.next_minus()),F(lnk.next_plus())
        t1,t2=floor(F(11*k,4)/high),floor(F(11*k,4)/low)
        near1,near2=floor(k*low**8),floor(k*high**8)
        assert t1==t2 and near1==near2
        t=t1
        p=root_floor(k**6,5)
        q=root_floor(k**5,3)
        assert p**5==k**6 and q**3==k**5 and k<near1<p<q
        samples=[k,near1,near1+1,p-1,p,p+1,q-1,q,q+1,k**19]
        labels=[]
        min_all=None
        for u in samples:
            if u<=near1:
                label="near"
            elif u>=q:
                label="far"
            else:
                label="middle-low" if u<=p else "middle-high"
            labels.append(label)
            if near1<=u<=q:
                js=windows(k,u,t)
                first,last=js.start,js.stop-1
                assert 0<first<=last
                width=F(t,last)
                power=3 if u<=p else 1
                assert width**4 >= k**power and width>=10**20
                # Every valid smaller j has at least this width, by monotonicity.
                assert F(t,first)>=width
                min_all=width if min_all is None else min(min_all,width)
        assert labels==["near","near","middle-low","middle-low","middle-low","middle-high","middle-high","far","far","far"]
        tested.append({"k_power_of_two":bits,"sieve_thresholds":[1,1000,10**20],
                       "positions":len(samples),"labels":labels,"floor_of_smallest_tested_width_digits":len(str(floor(min_all)))})
    # Each fixed location in {0,...,B} admits a threshold, but diagonal u=k+1 refutes uniformity.
    for B in [7,37,100]:
        assert all(all(u<=k for k in range(u,B+1)) for u in range(B+1))
        assert all(not k+1<=k for k in range(B+1))
    gaps=[F(89,10)-F(35,4),F(1,5)-F(7,40),F(27,25)-F(2121,2000)]
    assert gaps==[F(3,20),F(1,40),F(39,2000)]
    return {"large_integer_window_tests":tested,
            "quantifier_negative_control":"u=k+1 for each k. NativeConsumers also proves the infinite countermodel.",
            "strict_margins":[str(v) for v in gaps]}

if __name__=="__main__":
    result={"block":combinatorial(),"sieve":sieve(),"thresholds":thresholds()}
    if not __debug__:
        raise RuntimeError("Run the finite checks with Python assertions enabled")
    Path(sys.argv[1]).write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("Independent finite checks passed",result["block"]["blocks"],result["sieve"]["signed_expansions"])

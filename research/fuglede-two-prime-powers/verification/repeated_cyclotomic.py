"""Exact arithmetic at q³, once in each of characteristics two and three."""
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from math import gcd
import json
from pathlib import Path


def trim(v):
    while len(v)>1 and not v[-1]:
        v.pop()
    return v


def monic_quotient(numerator,denominator):
    rem=numerator.copy()
    result=[0]*(len(rem)-len(denominator)+1)
    while len(rem)>=len(denominator):
        shift=len(rem)-len(denominator)
        result[shift]=rem[-1]
        for i,c in enumerate(denominator):
            rem[i+shift]-=result[shift]*c
        trim(rem)
    assert rem==[0]
    return result


@lru_cache(None)
def cyclotomic(n):
    value=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            value=monic_quotient(value,cyclotomic(d))
    return value


def power(poly,e,q):
    value=[1]
    for _ in range(e):
        nxt=[0]*(len(value)+len(poly)-1)
        for i,x in enumerate(value):
            for j,y in enumerate(poly):
                nxt[i+j]=(nxt[i+j]+x*y)%q
        value=trim(nxt)
    return value


def inspect(p,a,q,b):
    n=p**a*q**b;m=p;left=p**a
    subgroup=[(n//m)*i for i in range(m)]
    interval=list(range(m))
    exponent=q**b-q**(b-1)
    assert [v%q for v in cyclotomic(n)]==power(cyclotomic(left),exponent,q)
    counts=[]
    for K,W in [(interval,subgroup),(subgroup,interval)]:
        orders={left//gcd(x-y,left) for x,y in permutations(K,2)}
        positions={j for j in range(a) if p**(j+1) in orders}
        missing=sorted(set(range(a))-positions)
        digit=[sum(value*p**j for value,j in zip(choice,missing)) for choice in product(range(p),repeat=len(missing))]
        C=[c for c in range(n) if c%left in digit]
        for shift in (0,1):
            sites=[(w+shift)%n for w in W]
            for x,y in permutations(K,2):
                exps=[(x-y)*w%n for w in sites]
                assert sorted((v-exps[0])%n for v in exps)==subgroup
            qcount=Counter((w+d)%left for w in sites for d in digit)
            top=Counter((w+c)%n for w in sites for c in C)
            assert len(qcount)==left and set(qcount.values())=={1}
            assert len(top)==n and set(top.values())=={1}
            counts.append({"K":K,"W":sites,"difference_orders":sorted(orders),"quotient_digits":digit,
                           "quotient_fibers":left,"full_fibers":n})
    return {"N":n,"p":p,"q":q,"a":a,"b":b,"mass":m,"cyclotomic_power_mod_q":exponent,"families":counts}


if __name__=="__main__":
    data=[inspect(3,2,2,3),inspect(2,2,3,3)]
    output=Path(__file__).with_name("repeated-cyclotomic.json")
    output.write_text(json.dumps(data,indent=2)+"\n")
    print(sum(c["full_fibers"] for d in data for c in d["families"]), "full fibers;",
          sum(c["quotient_fibers"] for d in data for c in d["families"]), "quotient fibers.")

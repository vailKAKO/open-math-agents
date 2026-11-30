"""Check native witnesses, all increasing pairs, and rational quotient-cut endpoints."""
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement
from math import comb,isqrt
import json

limit=512;primes=[p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))];stats=Counter();samples={}
for n in range(limit+1):
    fibres=defaultdict(list)
    for p in primes:
        if p>n:break
        if n < p*p:
            exponent=0;power=p
            while power<=n:exponent+=n//power;power*=p
            assert exponent==n//p;fibres[exponent].append(p)
    allw=[p for d in fibres.values() for p in d]
    bygap={(p,q) for p,q in combinations(sorted(allw),2) if n//p==n//q}
    assert bygap=={pair for d in fibres.values() for pair in combinations(d,2)}
    cuts=sorted(set([*range(2*(isqrt(n)+2)+1),2*n,2*n+2])) if n>=2 else [0]
    for k in cuts:
        # x=k/2 represents a*sqrt(n/log n). Take only x=0 at n=0,1 where the Lean scale vanishes.
        threshold=k//2+1;endpoint=n//threshold;occupied={j for j in fibres if 2*j>k};w=[p for j in occupied for p in fibres[j]]
        actual={p for p in primes if isqrt(n)<p<=endpoint}; assert actual==set(w) and len(w)==len(actual)
        pairs={(p,q) for p,q in bygap if 2*(n//p)>k};assert sum(comb(len(fibres[j]),2) for j in occupied)==len(pairs)
        assert all(n//p==n//q for p,q in pairs);assert 0<=len(w)-len(occupied)<=len(pairs)
        stats['rational_cutoffs']+=1;stats['nonempty_pair_cutoffs']+=bool(pairs);stats['empty_witness_cutoffs']+=not w
        stats['tested_increasing_pairs_with_cutoff']+=len(pairs);stats['closed_upper_prime_examples']+=bool(endpoint in actual and n%threshold==0)
        if n>=4 and k>0:
            D=4*n//(k*k)
            if D<2: assert not pairs;stats['gap_cap_below_two']+=1
            for p,q in pairs:
                assert k*p<2*n and k*q<2*n and (q-p)*k*k<4*n and 2<=q-p<=D
                assert p*p>n and p%2==q%2==1
        if n==39 and k==4:samples['n39_cutoff2']={'prime_witnesses':sorted(w),'occupied_bins':sorted(occupied),'increasing_pairs':sorted(pairs)}
    assert isqrt(n)**2!=n or isqrt(n) not in allw
hist=[m for m in combinations_with_replacement(range(7),4) if sum(m)==6 and sum(comb(v,2) for v in m)==3];assert hist==[(0,2,2,2),(1,1,1,3)]
samples['all_four_bin_histograms_at_moments_6_3']=[{'counts':m,'occupied':sum(v>0 for v in m)} for m in hist]
out={'n_range':[0,limit],**stats,'examples':samples}
print(json.dumps(out, sort_keys=True))

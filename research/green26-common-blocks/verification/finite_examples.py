"""Check small concrete matrices directly by the defining permutation and subset sums."""
from itertools import permutations,product
from math import prod,factorial
from pathlib import Path
import json

def permanent(M,p):
    return sum(prod(M[s[i]][i] for i in range(len(M))) for s in permutations(range(len(M))))%p

def stacked(pool,slots,selection):
    return [[pool[i][r][j] for i,j in selection] for _,r in slots]

def subset_sums(cols,p,n):
    sums={tuple([0]*n)}
    for col in cols:
        sums |= {tuple((x+y)%p for x,y in zip(v,col)) for v in sums}
    return sums

def extracted_cols(pool,selection):
    return [tuple(pool[i][r][j] for r in range(len(pool[i]))) for i,j in selection]

p,d,n,r=3,2,3,3
b=(2,0,2)
small=[[[1,1],[1,2]],[[0,1],[1,0]],[[2,2],[0,1]],[[1,2],[2,2]]]
matrices=[]
for i,M in enumerate(small):
    det=(M[0][0]*M[1][1]-M[0][1]*M[1][0])%p
    assert det
    matrices.append([[M[0][0],0,M[0][1]],[1+i%2,1+i%2,2-i%2],[M[1][0],0,M[1][1]]])
C=(p-1)*d
assert len(matrices)==C and all(B[i][j]==0 for B in matrices for i,j in product(range(n),repeat=2) if b[i]>b[j]); assert any(B[i][j]!=0 for B in matrices for i,j in product(range(n),repeat=2) if b[i]<b[j]); assert permanent(small[0],p)==0
sl=list(product(range(p-1),range(n)));glued={}; rows=[]
for a in range(r):
    fiber=[j for j in range(n) if b[j]==a]; slots=list(product(range(p-1),fiber)); choices=[]
    for local in product(fiber,repeat=len(slots)):
        selection=list(enumerate(local)); M=stacked(matrices,slots,selection); value=permanent(M,p)
        if value: choices.append((selection,value))
    assert choices; select,val=choices[-1]; glued.update(zip(slots,select));rows.append(dict(label=a,indices=fiber,local_nonzero_choices=len(choices),selected=select,permanent=val))
sel=[glued[s] for s in sl]; assert len(sel)==len(set(sel)) and len({i for i,j in sel})<len(sel); assert all(b[s[1]]==b[q[1]] for s,q in zip(sl,sel)); matrix=stacked(matrices,sl,sel); glob=permanent(matrix,p);assert glob==prod(v['permanent'] for v in rows)%p and glob!=0; selected_sums=subset_sums(extracted_cols(matrices,sel),p,n); all_cube_sums=subset_sums(extracted_cols(matrices,product(range(C),range(n))),p,n); assert len(selected_sums)==len(all_cube_sums)==p**n
positive=dict(prime=p,d=d,n=n,classifier=b,pool=matrices,local=rows,selected_occurrences=sel,stacked_permanent=glob,selected_subset_sums=len(selected_sums),full_cube_sum_cardinality=len(all_cube_sums))
p,n=5,2; I=[[1,0],[0,1]];B=[[1,1],[1,4]]; fam=[I,I,I,B]; slots=list(product(range(p-1),range(n))); selection=list(product(range(len(fam)),range(n))); vals=subset_sums(extracted_cols(fam,selection),p,n); missed=sorted(set(product(range(p),repeat=n))-vals); perm=permanent(stacked(fam,slots,selection),p);assert len(slots)==len(selection)==8 and perm==0 and missed;assert permanent([[1,1],[1,4]],p)==0 and (4-1)%p !=0; assert all(any(bi[i]>bi[j] and B[i][j]%p!=0 for i,j in product(range(2),repeat=2)) for bi in permutations(range(2)))
neg=dict(prime=p,d=1,n=n,pool=fam,ordered_source_and_target_slots=len(slots),all_occurrences_stacked_permanent=perm,permutation_terms_directly_summed=factorial(len(slots)),cube_sum_cardinality=len(vals),missing_targets=missed,admissible_singleton_orders=0)
out=dict(strict_upper_positive=positive,unrestricted_at_same_budget_negative=neg,term_convention='M[perm[i]][i]');Path('finite-results.json').write_text(json.dumps(out,indent=2)+'\n');print('positive', [(v['label'],v['indices'],v['permanent']) for v in rows],sel,glob,len(selected_sums));print('negative',perm,len(vals),missed)

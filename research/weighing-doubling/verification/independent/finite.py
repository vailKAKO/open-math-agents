"""Reconstruct the finite witnesses from the frozen Lean data and verify their integer matrices."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
source = (root / 'src/WeighingDoubling.lean').read_bytes()
assert sha256(source).hexdigest() == '45b33a777fc6e818ab1f90dedd6e55397270fa6b14c05e4e2af6aaa161d7aa1a'
text = source.decode()
seeds_text = text.split('private def seedRows', 1)[1].split('private def seedTwelve', 1)[0]
triples = [tuple(map(int, t)) for t in re.findall(r'!\[(-?\d+), (-?\d+), (-?\d+)\]', seeds_text)]
assert len(triples) == 48
coefficients = [triples[4*i:4*i+4] for i in range(12)]
masks_text = text.split('private def signMask', 1)[1].split('private def oddParity', 1)[0]
masks = {int(t): int(m) for t, m in re.findall(r'\| (\d+) => (\d+)', masks_text)}
parity = set(map(int, re.search(r'\| ([\d |]+) => true', text.split('private def oddParity',1)[1]).group(1).split('|')))
assert sorted(masks) == list(range(1,8)) and parity == {i for i in range(8) if i.bit_count()%2}


def matrix(n, entry):
    return [[entry(i,j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(v) for v in zip(*a)]


def product(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def minus(a):
    return [[-x for x in row] for row in a]


def signature(a, w):
    signs = set(x for row in a for x in row)
    ternary = signs <= {-1,0,1}
    skew = transpose(a) == minus(a)
    if ternary:
        cols = [(sum(1<<j for j,x in enumerate(r) if x==1),sum(1<<j for j,x in enumerate(r) if x==-1)) for r in a]
        def dot(r,s):
            pos,neg=cols[r];p,q=cols[s]
            return (pos&p).bit_count()+(neg&q).bit_count()-(pos&q).bit_count()-(neg&p).bit_count()
        gram=all(dot(i,j)==(w if i==j else 0) for i in range(len(a)) for j in range(i+1))
    else:
        gram=product(a,transpose(a))==matrix(len(a),lambda i,j:w*(i==j))
    return {'ternary':ternary,'row_gram':gram,'skew':skew}


def require_skew(a,w):
    assert all(signature(a,w).values()),(len(a),w)
    assert all(sum(x!=0 for x in row)==w for row in a)


def check_and_add_identity(a):
    n=len(a); h=matrix(n,lambda i,j:a[i][j]+(i==j)); result=signature(h,n)
    assert result=={'ternary':True,'row_gram':True,'skew':False}
    assert all(abs(x)==1 for row in h for x in row)
    return h


def published_gs(rows):
    # The paper's printed (p. 266) orientation uses opposite labels for the final two blocks.
    def circulant(row):
        return matrix(3,lambda i,j:row[(j-i)%3])
    a,b,d,c = map(circulant, rows)
    reflection=matrix(3,lambda i,j:int(i+j==2))
    reflected=lambda h:product(h,reflection)
    br,cr,dr=map(reflected,[b,c,d]);bt,ct,dt=map(lambda h:reflected(transpose(h)),[b,c,d])
    grid=[[a,br,cr,dr],[minus(br),a,dt,minus(ct)],[minus(cr),minus(dt),a,bt],[minus(dr),ct,minus(bt),a]]
    perm=[0,1,3,2]
    return matrix(12,lambda i,j:grid[perm[i//3]][perm[j//3]][i%3][j%3])


def native_twelve(rows):
    upper={(0,1):(1,1),(0,2):(2,1),(0,3):(3,1),(1,2):(3,-1),(1,3):(2,1),(2,3):(1,-1)}
    def entry(i,j):
        ib,x=divmod(i,3); jb,y=divmod(j,3)
        if ib==jb: return rows[0][(3+y-x)%3]
        lo,hi=sorted([ib,jb]); p,sgn=upper[lo,hi]
        k=(5-y-x if lo==0 else 1+x+y)%3
        return (sgn if ib==lo else -sgn)*rows[p][k]
    return matrix(12,entry)


s12={}
for w,rows in enumerate(coefficients):
    a=published_gs(rows)
    assert a==native_twelve(rows)
    if w==7:
        assert a==matrix(12,lambda i,j:0) and not signature(a,7)['row_gram']
    else:
        require_skew(a,w);s12[w]=a
assert set(s12)==set(range(12))-{7}


def signed_permutation(t, incorrect_parity=False):
    def cell(i,j):
        if i^j!=t: return 0
        k=masks[t]&i
        value=k.bit_count()%2
        if incorrect_parity and k==7: value=0
        return -1 if value else 1
    return matrix(8,cell)


es={t:signed_permutation(t) for t in masks}
for t,e in es.items():
    require_skew(e,1)
for (t,e),(s,f) in combinations(es.items(),2):
    assert product(e,f)==minus(product(f,e))
    assert all(e[i][j]*f[i][j]==0 for i in range(8) for j in range(8))
I=matrix(3,lambda i,j:int(i==j));J=matrix(3,lambda i,j:1);D=matrix(3,lambda i,j:2*I[i][j]-1)
assert product(D,D)==matrix(3,lambda i,j:4*I[i][j]-J[i][j]) and product(J,J)==matrix(3,lambda i,j:3)


def exceptional(w,incorrect=False):
    ps={t:signed_permutation(t,incorrect) for t in range(1,w-7)}
    blocks={**{t:D for t in [1,2,3]},4:J,5:I,6:I,7:I}
    def cell(i,j):
        u,a=divmod(i,3);v,b=divmod(j,3)
        return sum(ps[t][u][v]*blocks[t][a][b] for t in ps)
    return matrix(24,cell)


def native_exception(w):
    def cell(i,j):
        u,a=divmod(i,3);v,b=divmod(j,3);t=u^v
        if t==0:return 0
        if t<=3:block=1 if a==b else -1
        elif t==4:block=1
        else:block=int(t<=w-8 and a==b)
        return -block if (masks[t]&u) in parity else block
    return matrix(24,cell)


def double(a,bit):
    n=len(a)
    def cell(i,j):
        side,x=divmod(i,n);other,y=divmod(j,n);v=a[x][y];eps=bit*int(x==y)
        return ((v,v+eps),(v-eps,-v))[side][other]
    return matrix(2*n,cell)


s24={2*w+b:double(a,b) for w,a in s12.items() for b in [0,1]}
assert set(range(24))-set(s24)=={14,15}
for w in [14,15]:
    a=exceptional(w);assert a==native_exception(w);s24[w]=a
    assert signature(exceptional(w,True),w)=={'ternary':True,'row_gram':False,'skew':False}
assert set(s24)==set(range(24))
checked={}
for base,rounds in [({0:[[0]]},6),(s24,2)]:
    family=base
    for step in range(rounds+1):
        n=len(family[0]);assert set(family)==set(range(n));count=0
        for w,a in sorted(family.items()):require_skew(a,w);count+=1
        check_and_add_identity(family[n-1]);checked[n]={'skew_weights':count,'full_weight':n}
        if step<rounds:family={2*w+b:double(a,b) for w,a in family.items() for b in [0,1]}
malformed={
    'same_sign_offdiagonal_at_1':signature([[0,1],[1,0]],1),
    'nonternary_entry_at_4':signature([[0,2],[-2,0]],4),
    'incorrect_parity_7_at_14':signature(exceptional(14,True),14),
    'incorrect_parity_7_at_15':signature(exceptional(15,True),15),
    'unused_order12_seed_at_7':signature(native_twelve(coefficients[7]),7)}
assert malformed['same_sign_offdiagonal_at_1']=={'ternary':True,'row_gram':True,'skew':False}
assert malformed['nonternary_entry_at_4']=={'ternary':False,'row_gram':True,'skew':True}
result={'order_12_weights':sorted(s12),'signed_permutation_matrices':len(es),'anticommuting_and_disjoint_pairs':21,'skew_examples':sum(d['skew_weights'] for d in checked.values()),'full_weight_examples':len(checked),'orders':checked,'malformed':malformed}
(root/'finite-results.json').write_text(json.dumps(result,indent=2)+'\n');print('order12',sorted(s12),'skew examples',result['skew_examples'],'full weight examples',result['full_weight_examples'],'mutations',len(malformed))

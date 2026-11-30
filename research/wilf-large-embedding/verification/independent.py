"""Cross-check the archived Kunz box by ordinary membership and finite sums."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def members(mask):
    while mask:
        bottom = mask & -mask
        yield bottom.bit_length() - 1
        mask ^= bottom


def to_mask(values):
    return sum(1 << x for x in values)


def facts(bits, c, m):
    # All values >= c are present. Bit m is included even for c=0.
    limit = max(1, c) + m
    full = (1 << limit) - 1
    values = bits | (full ^ ((1 << c) - 1))
    positives = values & ~1
    assert next(members(positives)) == m
    assert c == 0 or not (values >> (c-1) & 1)
    sums = 0
    for x in members(positives):
        sums |= positives << x
    assert not (sums & full & ~values)
    atoms = tuple(members(positives & ~sums))
    # Integer predecessor membership realizes w-m outside N at w=0.
    ap = tuple(members(values & ~(values << m) & ((1 << (c+m)) - 1)))
    assert len(ap) == m and len({x % m for x in ap}) == m and ap[0] == 0
    assert (c == 0 or ap[-1] == c-1+m)
    D = tuple(x for x in ap[1:] if (sums >> x) & 1)
    assert len(atoms) + len(D) == m
    return atoms, ap, D


def classify(bits, c, m, atoms, ap, D):
    left = set(members(bits))
    n, e = len(left), len(atoms)
    if m > 2*e:
        return dict(kind="complement")
    assert c <= e*n
    if not c:
        return dict(kind="zero")
    gaps = set(range(c)) - left
    if len(D) <= 2:
        # Positive shifts >= c need no checks. A peak has no shift into another gap.
        peaks = {f for f in gaps if all(f+s not in gaps for s in left if s)}
        assert all(any(p-g in left for p in peaks if p >= g) for g in gaps)
        assert len(peaks) + 1 <= e and c <= (len(peaks)+1)*n
        return dict(kind="few_decomposables", peaks=sorted(peaks))
    a, b = ap[1:3]
    L, rem = divmod(c-1, m)
    rho = rem+1
    assert c == m*L+rho and a < b < c and a+b < c+m
    qa, ra = divmod(a, m)
    qb, rb = divmod(b, m)
    assert 1 <= qa <= qb <= L and 0 < ra < m and 0 < rb < m and ra != rb
    assert qa+qb <= L+1
    base = {x for x in left if x % m == 0 or (x < m*L and x % m in (ra, rb))}
    assert len(base) == 3*L+1-qa-qb
    extra = left-base
    if qa+qb == L+1:
        extended = {x for x in left if x % m in (0,ra,rb)}
        assert ra+rb < rho and len(extended) == 2*L+2 <= n
        kind = "equal_quotient_sum"
    elif extra:
        assert len(base) >= 2*L+1 and n >= 2*L+2
        kind = "strict_with_extra"
    else:
        assert set(D) == {2*a, a+b, 2*b}
        assert [x for x in ap[1:] if x<c] == [a,b]
        assert rho <= min(ra,rb) and rho <= m-2 and m == e+3
        assert 2*L+1 <= n and e*n-c >= L*(2*e-m)+e-rho
        if rho > e:
            assert e >= 4 and L > 0 and m+1 <= 2*e and rho <= e+1
        kind = "strict_no_extra" if e != 3 else "strict_no_extra_m6"
    return dict(kind=kind, a=a,b=b,L=L,rho=rho, q=[qa,qb], residues=[ra,rb],
                base=sorted(base),extra=sorted(extra), wilf_surplus=e*n-c)


def check_box():
    bounds = {m: 8 if m <= 6 else 4 for m in range(2,10)}
    total = Counter()
    valid = Counter()
    by_m = {}
    kinds = Counter()
    comparisons = sha256()
    few_sizes = Counter()
    tails = Counter()
    first, sparse_cases = {}, []
    for m, K in bounds.items():
        cap = m*(K+1)
        capmask = (1 << cap)-1
        levels = [[to_mask(range(r+k*m,cap,m)) for k in range(1,K+1)] for r in range(1,m)]
        counts = Counter()
        for columns in product(*levels):
            total[m] += 1
            # Read the whole membership window. Above cap every residue is present.
            values = to_mask(range(0,cap,m)) + sum(columns)
            c = (capmask ^ values).bit_length()
            mask = (1 << c)-1
            bits = values & mask
            # With a full tail, precisely sums below c can violate closure.
            if any((bits << x) & (mask ^ bits) for x in members(bits & ~1)):
                continue
            valid[m] += 1
            atoms, ap, D = facts(bits, c, m)
            data = classify(bits,c,m,atoms,ap,D)
            kind = data["kind"]
            counts[kind] += 1
            kinds[kind] += 1
            if kind != "complement":
                row = [m, total[m], kind, len(atoms), c, sorted(ap,key=lambda x:x%m), list(members(bits))]
                comparisons.update((json.dumps(row, separators=(",", ":"))+"\n").encode())
            if kind == "few_decomposables":
                few_sizes[len(D)] += 1
            if kind.startswith("strict_no_extra"):
                sparse_cases.append([m,len(atoms),c,data["rho"],len(list(members(bits)))])
                tails[(len(atoms),data["rho"])] += 1
            if kind not in first:
                first[kind] = dict(m=m,e=len(atoms),c=c,ap=sorted(ap,key=lambda x:x%m),left=list(members(bits)))
        by_m[m] = counts
    return dict(raw=sum(total.values()), closed=sum(valid.values()), eligible=sum(kinds.values())-kinds['complement'],
                counts=dict(kinds), raw_by_m=dict(total), closed_by_m=dict(valid), branches_by_m=by_m,
                few_by_D=few_sizes, sparse_by_e_rho={str(k):v for k,v in sorted(tails.items())},
                first=first, sparse_rows=sparse_cases, accepted_records_sha256=comparisons.hexdigest())


def generated(gens):
    # Once m consecutive values are reachable by generator DP, adding m proves the whole tail.
    m = min(gens)
    reached = [True]
    consecutive = 1
    x = 0
    while consecutive < m:
        x += 1
        reached.append(any(x >= g and reached[x-g] for g in gens))
        consecutive = consecutive+1 if reached[-1] else 0
    c = x+1-m
    left = [x for x in range(c) if reached[x]]
    bits = to_mask(left)
    atoms, ap, D = facts(bits,c,m)
    assert sorted(gens) == list(atoms)
    branch = classify(bits,c,m,atoms,ap,D)
    gaps = set(range(c))-set(left)
    branch["peaks"] = sorted(f for f in gaps if all(f+s not in gaps for s in left if s))
    return dict(gens=gens,m=m,e=len(atoms),c=c,n=len(left),left=left,apery=list(ap),
                D=list(D),**branch)


if __name__ == "__main__":
    data = check_box()
    assert data["raw"] == 123464 and data["eligible"] == 35141
    old = {"few_decomposables":29518,"equal_quotient_sum":699,"strict_with_extra":4904,"strict_no_extra":20}
    assert old == {k:v for k,v in data["counts"].items() if k!="complement"}
    data["generators"] = [generated(g) for g in [[1],list(range(7,14)),[4,5],[6,7,16],[6,7,8],[7,9,10,22],[7,11,12,20],[5,6]]]
    data["paper_example_7"] = [generated(g) for g in [[7,8,10,19]]]
    # Exhaust the necessary residues for the exceptional tail, in both possible orders.
    pairs = [(a,b) for a,b in product(range(6),repeat=2) if 4 <= a and 4 <= b and a != b]
    assert pairs == [(4,5),(5,4)] and all((a+b)%6 == 3 for a,b in pairs)
    data["exceptional_tail"] = [{"ra":a,"rb":b,"sum_mod_6":(a+b)%6,"max_apery_mod_6":(4-1+6)%6} for a,b in pairs]
    root = Path(__file__).resolve().parents[1]
    (root/"audits/finite.json").write_text(json.dumps(data,indent=2)+"\n")
    print("raw",data["raw"],"closed",data["closed"],"eligible",data["eligible"])
    print("branches",data["counts"])
    print("few by |D|",data["few_by_D"])
    print("no-extra (e,rho)",data["sparse_by_e_rho"])
    for row in data["generators"] + data["paper_example_7"]:
        print(row)
    print("exceptional ordered pairs",pairs)

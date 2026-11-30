"""Exercise the three-column Wilf argument on bounded Kunz coordinates."""

from collections import Counter
from itertools import combinations_with_replacement, product


def analyze(m, levels):
    apery = [0] + [r + m * k for r, k in enumerate(levels, 1)]
    if any(apery[i] + apery[j] < apery[(i+j) % m]
           for i in range(1, m) for j in range(i, m)):
        return
    positive = sorted(apery[1:])
    decomposable = {a + b for a, b in combinations_with_replacement(positive, 2)
                    if a + b in apery}
    e, c = m - len(decomposable), max(apery) - m + 1
    if m > 2 * e:
        return
    t = [x for x in range(c) if x >= apery[x % m]]
    if len(decomposable) <= 2:
        assert c <= e * len(t)
        return ('few_decomposables', (m, e, c, apery, t))
    a, b = positive[:2]
    L = (c - 1) // m
    rho = c - L * m
    qa, qb = a // m, b // m
    assert a < b < c and a + b < c + m and qa + qb <= L + 1
    def column(x, end):
        return {x + (m * i) for i in range(max(end - x // m, 0))}
    base = column(0, L+1) | column(a, L) | column(b, L)
    assert len(base) == L+1 + L-qa + L-qb and base <= set(t)
    if qa + qb == L + 1:
        assert a % m + b % m < rho
        assert len(t) >= 2 * L + 2
        kind = 'equal_quotient_sum'
    elif set(t) - base:
        assert len(t) >= 2 * L + 2
        kind = 'strict_with_extra'
    else:
        assert m == e + 3 and rho <= m - 2 and L > 0
        if e == 3:
            assert m == 6 and rho <= 3
            kind = 'strict_no_extra_m6'
        else:
            kind = 'strict_no_extra'
    assert c <= e * len(t)
    return kind, (m, e, c, apery, t)


counts = Counter()
first = {}
total = 0
for m in range(2, 10):
    maxlevel = 8 if m <= 6 else 4
    for levels in product(range(1, maxlevel + 1), repeat=m-1):
        total += 1
        row = analyze(m, levels)
        if row:
            kind, data = row
            counts[kind] += 1
            first.setdefault(kind, data)
print(total, 'coordinate vectors tested')
for kind, n in counts.items():
    print(kind, n, 'first (m,e,c,Apery,sporadics):', first[kind])

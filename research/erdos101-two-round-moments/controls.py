"""Exact finite controls independent of the Lean proof."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, prod
import json


def check(condition, label):
    if not condition:
        raise ValueError(label)


def moments(q, supports):
    universe = sorted(set().union(*supports))
    totals = [0] * len(supports)
    pair_totals = Counter()
    deviation = failed = 0
    count = q ** len(universe)
    for labels in product(range(q), repeat=len(universe)):
        zero = {a for a, c in zip(universe, labels) if c == 0}
        weights = [q ** len(s) if s <= zero else 0 for s in supports]
        for i, x in enumerate(weights):
            totals[i] += x
            for j, y in enumerate(weights):
                pair_totals[i, j] += x * y
        deviation += (sum(weights) - len(weights)) ** 2
        failed += sum(x > 0 for x in weights) < 2
    check(all(v == count for v in totals), 'unit mean')
    covariance = 0
    for i, s in enumerate(supports):
        for j, t in enumerate(supports):
            cross = Fraction(pair_totals[i, j], count)
            check(cross == q ** len(s & t), 'pair mean')
            covariance += cross - 1
    check(Fraction(deviation, count) == covariance, 'variance including diagonal')
    return {'q': q, 'sizes': list(map(len, supports)), 'labellings': count,
            'variance': str(covariance), 'failure': str(Fraction(failed, count))}


def pairings(points):
    if not points:
        yield ()
        return
    a, *rest = points
    for b in rest:
        for tail in pairings([x for x in rest if x != b]):
            yield (frozenset((a, b)),) + tail


def anchor_cover():
    points = list(range(8))
    outcomes = Counter()
    for matching in pairings(points):
        for k in (4, 5):
            for chosen in combinations(points, k):
                q = set(chosen)
                covered = any(pair <= q for pair in matching)
                outcomes[k, covered] += 1
                if k == 5:
                    check(covered and any(len(q & (a | b)) >= 3 for a, b in
                                          (matching[:2], matching[2:])), 'five-anchor cover')
    check(outcomes[4, False] == 105 * 16 and outcomes[5, True] == 105 * comb(8, 5), 'cover counts')
    # The two four-anchor witnesses may themselves overlap.
    count = 0
    first = (frozenset((0, 1)), frozenset((2, 3)))
    for four in combinations(points, 4):
        for other in pairings(four):
            pairs = first + other
            for selected in combinations(set().union(*pairs), 5):
                check(any(p <= set(selected) for p in pairs), 'overlapping witness pairs')
                count += 1
    return {'four_without_pair': outcomes[4, False], 'four_with_pair': outcomes[4, True],
            'five_with_pair': outcomes[5, True], 'two_witness_five_subsets': count}


def degree_boundary():
    q, m = 2, 256
    sizes = (1, 127, 128, 128, 128)
    d = sum(sizes)
    # Five disjoint blocks of eight anchors. Repeated supports are distinct carrier indices.
    fail_mass = num = den = 0
    equal = []
    for hits in product((0, 1), repeat=len(sizes)):
        multiplicity = prod(1 if hit else 255 for hit in hits)
        good = sum(k * hit for hit, k in zip(hits, sizes))
        weight = q**8 * good
        den += multiplicity
        num += multiplicity * (weight - d)**2
        if good <= 1:
            fail_mass += multiplicity
            check(4*(d-weight)**2 >= d*d, 'pointwise Chebyshev cutoff')
            if 2*weight == d:
                equal.append(hits)
    check(q**8 == m and d == 2*m and den == q**40, 'boundary parameters')
    check(equal == [(1, 0, 0, 0, 0)], 'unique one-hit equality profile')
    check(Fraction(num, den) == 255 * sum(k*k for k in sizes), 'boundary row variance')
    check(Fraction(fail_mass, den) == Fraction(255, 256)**4, 'boundary probability')
    check(max(sizes) <= min(16*40, 128), 'both row count bounds')
    check(Fraction(fail_mass, den) <= Fraction(2*(16*40*q**4+128*q**8), m), 'vertex inequality')
    check(2*(511-256) < 511 and 2*256 > 2*255, 'strictly outside the cutoff')
    check(1 < 5**8 and 19*1 <= 2*19*(32*1*5**4+128*5**8), 'small-m trivial cost')
    return {'q': q, 'm': m, 'degree': d, 'one_hit_weight': 256, 'probability': str(Fraction(fail_mass, den)),
            'profiles': 32, 'labellings': den, 'variance': str(Fraction(num, den))}


def affine_control():
    def line(p, q):
        a, b = q[1]-p[1], p[0]-q[0]
        c = -(a*p[0] + b*p[1])
        g = gcd(gcd(abs(a), abs(b)), abs(c))
        sign = 1 if a > 0 or (a == 0 and b > 0) else -1
        return tuple(sign*v//g for v in (a, b, c))

    def on(p, l):
        return l[0]*p[0] + l[1]*p[1] + l[2] == 0

    u = [(x, y) for y in (0, 10) for x in (0, 1, 3, 7)] + [(0, 2), (0, 6)]
    witnesses = {}
    anchors = set()
    for i, (x, y) in enumerate(u):
        pairs = [((x+s, y+s*s), (x-s, y-s*s)) for s in (31+2*i, 32+2*i)]
        first, second = (line(*p) for p in pairs)
        check(first != second and on((x, y), first) and on((x, y), second), 'generation')
        supports = set().union(*pairs)
        check(len(supports) == 4, 'four-anchor witness')
        witnesses[x, y] = supports
        anchors.update(supports)
    t = anchors | set(u)
    lines = Counter(line(p,q) for p,q in combinations(t, 2))
    check(len(t) == 50 and max(lines.values()) == comb(4,2), 'exact global cap')
    carriers = [(0,1,0), (0,1,-10), (1,0,0)]
    check(carriers[0][:2] == carriers[1][:2] and carriers[0] != carriers[1], 'parallel carriers')
    check(all(sum(on(p,l) for p in u) == 4 and not any(on(p,l) for p in anchors)
              for l in carriers), 'four-point traces and avoidance')
    x = (0, 0)
    star = [l for l in carriers if on(x,l)]
    contacts = [tuple(p for p in u if p != x and on(p,l))[:2] for l in star]
    check(len(star) == 2 and len(set().union(*contacts)) == 4, 'distinct disjoint contacts')
    supports = [set().union(*(witnesses[p] for p in contact)) for contact in contacts]
    check(all(len(s)==8 for s in supports) and supports[0].isdisjoint(supports[1]), 'native prescriptions')
    # Both incident witnesses belong to original A even if only one carrier is retained.
    check(len([l for l in star if l in carriers[:1]]) == 1 and len(star) == 2, 'original family guard')
    five = t | {(9, 0)}
    check(sum(on(p, carriers[0]) for p in five) == 5, 'violated cap after one insertion')
    axis = [(k, 0) for k in range(5)]
    check(len(set(axis[:4]) - set(axis[:2])) == 2 and len(set(axis) - set(axis[:2])) == 3,
          'two distinct anchors consume two slots')
    return {'anchors': len(anchors), 'total_points':len(t), 'carriers':len(carriers), 'degree_at_x':len(star),
            'max_collinear':4, 'with_fifth_point':5, 'q1':moments(1,supports)}


def run():
    s = set(range(8))
    t = {0, 1, 2, 3, 8, 9}
    v = {0, 1, 2, 3, 4, 9}
    check(len(s&t)==4 and len(s&v)==5 and len(t)!=len(s), 'overlap inputs')
    cases = [moments(2, [s, s.copy(), t, v, {8, 9}, set()]),
             moments(3, [{4, 6}, {4, 7}, set()]), moments(1, [s, t, v]), moments(2, [])]
    check(cases[2]['variance'] == cases[2]['failure'] == '0' and cases[3]['failure']=='1',
          'q=1 and empty star')
    return {'moments':cases, 'anchor_cover':anchor_cover(), 'degree_boundary':degree_boundary(),
            'integer_plane':affine_control()}


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, indent=2))

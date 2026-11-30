#!/usr/bin/env python3
"""Finite controls for primitivity, simultaneous affine coordinates and dependent orbit images."""
from itertools import combinations, permutations, product
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compose(a, b):
    return tuple(a[x] for x in b)


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def conjugate(g, a):
    return compose(compose(g, a), inverse(g))


def cyclic(n):
    return {tuple((x + shift) % n for x in range(n)) for shift in range(n)}


def proper_blocks(group, n):
    result = []
    for k in range(2, n):
        for subset in combinations(range(n), k):
            block = set(subset)
            if all((translate := {g[x] for x in block}) == block or
                   translate.isdisjoint(block) for g in group):
                result.append(subset)
    return result


def binary_linear(d):
    order = 2 ** d
    maps = set()
    for cols in product(range(order), repeat=d):
        values = []
        for x in range(order):
            y = 0
            for j in range(d):
                if x & (1 << j):
                    y ^= cols[j]
            values.append(y)
        if len(set(values)) == order:
            maps.add(tuple(values))
    return maps


def controls():
    c3_blocks, c4_blocks = proper_blocks(cyclic(3), 3), proper_blocks(cyclic(4), 4)
    require(c3_blocks == [] and c4_blocks == [(0, 2), (1, 3)], "regular prime/cyclic composite")
    binary2 = {tuple(v ^ b for v in a) for a in binary_linear(2) for b in range(4)}
    require(len(binary2) == 24 and cyclic(4) <= binary2, "C4 still has external affine coordinates")
    require(len({a for a in cyclic(4) if compose(a,a) == tuple(range(4))}) == 2,
            "C4 has no transitive exponent-two subgroup on four points")

    # Two surjective restrictions, with one additional singleton orbit.
    diagonal = {tuple((x+s) % 3 for x in range(3)) +
                tuple(3+(x+s) % 3 for x in range(3)) + (6,) for s in range(3)}
    images = [{tuple(g[x] for x in orbit) for g in diagonal} for orbit in ((0,1,2),(3,4,5),(6,))]
    joint = {(g[:3],g[3:6],g[6:]) for g in diagonal}
    possible = set(product(*images))
    require([len(i) for i in images] == [3,3,1] and len(joint) == 3 and len(possible-joint) == 6,
            "the independent coordinate generators need not lift")
    require(all(len({g[x] for g in diagonal}) == (1 if x == 6 else 3) for x in range(7)),
            "actual orbit sizes")

    # A fixed affine group on five labels and a conjugate C5 distinguished by g versus inverse(g).
    aff5 = {tuple((a*x+b) % 5 for x in range(5)) for a in range(1,5) for b in range(5)}
    shifts = cyclic(5)
    direction = None
    for g in permutations(range(5)):
        moved = {conjugate(inverse(g), a) for a in shifts}
        if not moved <= aff5 and not {conjugate(inverse(g), a) for a in moved} <= aff5:
            require({conjugate(g,a) for a in moved} <= aff5, "conjugating direction")
            direction = g
            break
    require(direction is not None and len(aff5) == 20, "fixed container and distinct labeling")
    distinct_c5 = {frozenset(conjugate(g,a) for a in shifts) for g in permutations(range(5))}
    require(len(distinct_c5) == 6 and sum(s <= aff5 for s in distinct_c5) == 1,
            "a common affine container acts after subgroup-specific conjugacy")

    # A concrete full affine container need not satisfy the solvability premise of the transfer.
    gl = binary_linear(3)
    inv = {a:inverse(a) for a in gl}
    commutators = {compose(compose(compose(a,b),inv[a]),inv[b]) for a in gl for b in gl}
    require(len(gl) == 168 and commutators == gl, "perfect linear subgroup of AGL(3,2)")
    agl = {tuple(x ^ b for x in a) for a in gl for b in range(8)}
    require(gl <= agl and len(agl) == 1344, "linear subgroup stays inside affine container")

    return {"regular_action_proper_blocks":{"C3":c3_blocks,"C4":c4_blocks},
            "C4_exponent_two_subgroup_order":2, "AGL_2_2_order":len(binary2),
            "diagonal_C3":{"orbit_lengths":[3,3,1],"joint_order":len(joint),
                           "independent_product_order":len(possible),"missing_image_tuples":6},
            "degree_five":{"fixed_affine_order":len(aff5),"labelled_C5_subgroups":len(distinct_c5),
                           "already_inside":1,"distinguishing_conjugator":direction},
            "degree_eight":{"affine_order":len(agl),"linear_order":len(gl),
                            "distinct_linear_commutators":len(commutators)}}


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2))

#!/usr/bin/env python3
"""Exact finite controls for the two universally quantified smooth-case claims."""
from fractions import Fraction
from functools import reduce
from itertools import combinations
import json
from math import gcd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return n >= 2 and all(n % k for k in range(2, n) if k*k <= n)


def smooth(values, strict=True):
    size = len(values)
    if 0 in values:
        # Every prime divides zero. A prime at least the cardinality violates either bound.
        p = max(size, 2)
        while not prime(p):
            p += 1
        require(0 % p == 0 and 2*p > size, "zero boundary")
        return False
    for a in values:
        for p in range(2, a+1):
            if prime(p) and a % p == 0 and (2*p >= size if strict else 2*p > size):
                return False
    return True


def inputs(values, strict=True):
    return bool(values) and 0 not in values and reduce(gcd, values, 0) == 1 and smooth(values, strict)


def pairs(values):
    return [(a,b) for a in values for b in values if gcd(a,b) <= Fraction(a,len(values))]


def controls():
    five, one = (1,2,4,8,16), (1,)
    by_size, relaxed = [], []
    tested = 0
    for k in range(6):
        valid, weak = [], 0
        for values in combinations(range(17), k):
            tested += 1
            if inputs(values):
                valid.append(values)
            if inputs(values, False):
                weak += 1
            if values and k <= 4 and smooth(values):
                require(values == one, "minimum uses smoothness and nonemptiness alone")
        by_size.append(valid)
        relaxed.append(weak)
    require(tested == 9402 and by_size == [[],[one],[],[],[],[five]], "native input classification")
    require(relaxed[4] == 4 and inputs((1,2,4,8), False) and not inputs((1,2,4,8)),
            "strict four-element boundary")
    six = (1,2,3,4,8,16)
    require(inputs(six, False) and not inputs(six), "strict p=3 boundary")
    witnessed = pairs(five)
    require(witnessed == [(8,1),(16,1),(16,2)] and pairs(one) == [(1,1)], "ordered native rational pairs")
    require(all(a != b for a,b in witnessed) and (1,16) not in witnessed, "role of numerator")
    require(Fraction(16,len(five)) == Fraction(16,5), "rational division")
    scaled = tuple(2*a for a in five)
    require(smooth(scaled) and reduce(gcd,scaled)==2 and not inputs(scaled), "gcd normalization")
    require((0,0) in pairs((0,1)) and not smooth((0,1)), "diagonal needs positivity")
    return {"exhaustive_domain":"subsets of {0,...,16}, cardinality at most 5",
            "sets_checked":tested,"admissible_by_cardinality":by_size,
            "relaxed_admissible_counts":relaxed,"five_ordered_witnesses":witnessed,
            "singleton_ordered_witnesses":pairs(one),"five_test_quotient":str(Fraction(16,5)),
            "reversed_16_1_valid":False,"gcd_of_scaled_control":reduce(gcd,scaled),
            "weak_p3_equality":list(six),"zero_diagonal_without_positivity":True}


if __name__ == "__main__":
    print(json.dumps(controls(), indent=2))

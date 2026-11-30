"""Independent integer Fourier sums and ordered representation counts for the frozen examples."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json


# Coefficients in ascending degree. Reduce powers of a primitive n-th root in Z[X]/Phi_n.
PHI = {1: [-1, 1], 4: [1, 0, 1], 18: [1, 0, 0, -1, 0, 0, 1],
       36: [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]}


def check(test, message):
    if not test:
        raise ValueError(message)


@cache
def root(n, exponent):
    modulus = PHI[n]
    degree = len(modulus) - 1
    exponent %= n
    poly = [0] * max(degree, exponent + 1)
    poly[exponent] = 1
    for i in range(len(poly) - 1, degree - 1, -1):
        lead = poly[i]
        for j, c in enumerate(modulus):
            poly[i - degree + j] -= lead * c
    return tuple(poly[:degree])


def fourier(n, points, frequency):
    return tuple(map(sum, zip(*(root(n, (frequency * w) % n) for w in points))))


def spectral(n, spectrum, points):
    check(len(spectrum) == len(set(spectrum)) and len(points) == len(set(points)), "Duplicated set entry")
    return len(spectrum) == len(points) > 0 and all(
        not any(fourier(n, points, a - b)) for a, b in permutations(spectrum, 2))


def preimage(m, d, base):
    return tuple(i for i in range(m * d) if i % m in base)


def slices(m, d, points):
    return [tuple(x for x in range(m) if d * x + r in points) for r in range(d)]


def counts(n, points, complement):
    sums = Counter((w + c) % n for w in points for c in complement)
    return [sums[x] for x in range(n)]


def all_partners_36(k):
    # Difference 18 forces equal counts of even and odd points in any size-six partner.
    check(18 in k and 0 in k, "Order-two Fourier equation is required")
    diffs = sorted({(a - b) % 36 for a, b in permutations(k, 2)})
    def signature(triple):
        return tuple(c for delta in diffs for c in fourier(36, triple, delta))
    odd = defaultdict(list)
    for t in combinations(range(1, 36, 2), 3):
        odd[signature(t)].append(t)
    partners = set()
    for t in combinations(range(0, 36, 2), 3):
        desired = tuple(-c for c in signature(t))
        for other in odd.get(desired, ()):
            partners.add(tuple(sorted(t + other)))
    return diffs, partners


def main():
    m, d, n = 18, 2, 36
    base = (0, 1, 2)
    k = (0, 1, 2, 18, 19, 20)
    physical = [(0, 1, 12, 13, 24, 25), (0, 3, 12, 15, 24, 27)]
    c0 = tuple(range(6))
    lifted = tuple(d * c for c in c0)
    check(k == preimage(m, d, base) and len(k) == d * len(base), "Full frequency fibers")
    check(all({(w + t) % n for w in physical[0]} != set(physical[1]) for t in range(n)),
          "Two independent physical sets")
    phase_count = 0
    negative_differences = 0
    for x, y, r, xi in product(range(m), range(m), range(d), range(n)):
        actual = ((d * x + r) - (d * y + r)) * xi
        expected = d * ((x - y) * (xi % m))
        check((actual - expected) % n == 0, "Signed character mismatch")
        phase_count += 1
        negative_differences += x < y
    check(((1 + 1) % n) != (1 + 1) % d, "Carry must obstruct componentwise addition")
    diffs, partners = all_partners_36(k)
    check(set(physical) <= partners and len(partners) == 36, "Fixed-spectrum family")
    quotient_choices = {t for t in combinations(range(m), 3) if spectral(m, base, t)}
    all_slices = {s for w in partners for s in slices(m, d, w)}
    check(len(quotient_choices) == 6 and all_slices == quotient_choices, "Exact quotient spectra")
    check(all(counts(m, s, c0) == [1] * m for s in all_slices), "Quotient ordered representations")
    check(all(spectral(n, k, w) and counts(n, w, lifted) == [1] * n for w in partners),
          "One fixed lifted complement must tile every actual partner")
    one_only = (0, 1, 2, 6, 7, 8)
    witness_counts = [counts(n, w, one_only) for w in physical]
    check(witness_counts[0][1] == 2 and witness_counts[1] == [1] * n,
          "A valid individual complement can fail on the other set")
    bad_k = tuple(range(6))
    bad_w = tuple(range(0, n, 6))
    bad_slices = slices(m, d, bad_w)
    check(spectral(n, bad_k, bad_w) and preimage(m, d, {x % m for x in bad_k}) != bad_k,
          "Counterexample must attain native spectrality and fail full preimage")
    check([len(s) for s in bad_slices] == [6, 0] and 0 in bad_k and 18 not in bad_k,
          "Wrong counterexample slices or collision")
    boundary = []
    for qm, stride, l, w, c in [(1, 4, (0,), tuple(range(4)), (0,)),
                                (18, 1, (0,), (1,), tuple(range(18))),
                                (1, 1, (0,), (0,), (0,))]:
        ambient = qm * stride
        kk = preimage(qm, stride, l)
        cut = slices(qm, stride, w)
        check(spectral(ambient, kk, w) and all(spectral(qm, l, s) for s in cut) and
              counts(ambient, w, [stride * v for v in c]) == [1] * ambient, "Unit boundary")
        boundary.append({"M": qm, "d": stride, "W": w, "K": kk, "slices": cut, "quotient_C": c})
    ten = preimage(m, d, tuple(range(5)))
    check(len(ten) == 10 and n % 10 != 0, "Empty-family parameters")
    print(json.dumps({
        "method": "Exact integer coefficients modulo Phi_n; direct counts of ordered pairs",
        "N": n, "M": m, "d": d, "K0": base, "K": k, "quotient_C": c0, "lifted_C": lifted,
        "signed_phase_inputs": phase_count, "inputs_with_negative_x_minus_y": negative_differences,
        "W": [{"set": w, "slices": slices(m, d, w), "native_distinct_ordered_frequency_pairs": 30,
               "upstairs_representation_multiplicities": counts(n, w, lifted)} for w in physical],
        "exhaustive_fixed_K": {"frequency_differences": diffs, "parity_balanced_candidates": 816 ** 2,
            "compatible_W": sorted(partners), "quotient_slices": sorted(all_slices),
            "upstairs_target_counts_equal_one": len(partners) * n},
        "individual_choice_control": {"candidate": one_only, "multiplicities": witness_counts},
        "without_periodicity": {"K": bad_k, "W": bad_w, "slices": bad_slices,
            "sizes": list(map(len, bad_slices)), "same_quotient_distinct_membership": [0, 18]},
        "unit_boundaries": boundary, "empty_family": {"K": ten, "m": 10, "family_size": 0}
    }, indent=2))


if __name__ == "__main__":
    main()

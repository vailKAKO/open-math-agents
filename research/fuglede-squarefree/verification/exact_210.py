"""Check two different actual spectra and both orders of odd-prime deletion using integer arithmetic."""
from collections import Counter
from itertools import permutations
import json


def spectral_rows(n, sites, frequencies):
    assert len(sites) == len(frequencies) == 3 and n % 3 == 0
    # Every accepted sum is 1 + z + z² for a primitive cube root z.
    roots = [0, n // 3, 2 * n // 3]
    rows = []
    for a, b in permutations(frequencies, 2):
        phases = [(a - b) * w % n for w in sites]
        assert sorted(phases) == roots
        rows.append({"frequencies": [a, b], "exponents_mod_N": phases})
    return rows


def compositions(order):
    before = list(range(order[0]))
    for n in order[1:]:
        before = [x % n for x in before]
    return before


def multiplicities(n, sites, complement):
    counts = Counter((w + c) % n for w in sites for c in complement)
    return dict(sorted(Counter(counts[x] for x in range(n)).items()))


def main():
    n, m = 210, 3
    pairs = [
        ([0, 22, 158], [0, 70, 140]),
        ([0, 70, 140], [3, 13, 32]),
    ]
    chains = [[210, 42, 6, 3], [210, 30, 6, 3]]
    assert all(compositions(chain) == [x % m for x in range(n)] for chain in chains)
    kernel = [c for c in range(n) if c % m == 0]
    wrong = [c for c in range(n) if c % (n // m) == 0]
    assert len(kernel) == 70 and len(wrong) == 3
    branches = []
    for sites, frequencies in pairs:
        records = {}
        for order in sorted({x for chain in chains for x in chain}):
            w = sorted({x % order for x in sites})
            k = sorted({x % order for x in frequencies})
            records[order] = {"sites": w, "frequencies": k, "orthogonal_rows": spectral_rows(order, w, k)}
        correct = multiplicities(n, sites, kernel)
        cofactor = multiplicities(n, sites, wrong)
        assert correct == {1: n} and cofactor.get(0, 0) > 0
        branches.append({"stages": records, "kernel_representations": correct, "cofactor_representations": cofactor})
    result = {"modulus": n, "size": m, "chains": chains, "kernel_size": len(kernel), "inputs": branches,
              "orthogonality_note": "Six ordered frequency pairs at each of five moduli, for each of two spectral pairs."}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

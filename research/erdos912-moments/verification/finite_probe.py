"""Controls for reciprocal endpoints and the binomial remainder."""
from math import comb, isqrt


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def fibre(n, j, primes):
    return [p for p in primes if p <= n and n < p * p and n // p == j]


def moment(counts, order):
    return sum(comb(c, order) for c in counts)


def occupied(counts):
    return sum(c > 0 for c in counts)


def check_remainder(counts):
    for terms in range(9):
        partial = sum((-1)**k * moment(counts, k + 1) for k in range(terms))
        assert abs(occupied(counts) - partial) <= moment(counts, terms + 1)


primes = [p for p in range(301) if is_prime(p)]
fibre_checks = 0
for n in range(301):
    counts = []
    for j in range(1, n + 2):
        actual = fibre(n, j, primes)
        interval = [p for p in primes if max(isqrt(n), n // (j + 1)) < p <= n // j]
        assert actual == interval
        fibre_checks += 1
        counts.append(len(actual))
    check_remainder(counts)

assert 7 in fibre(14, 2, primes)
assert 7 not in fibre(21, 2, primes)
assert 7 not in fibre(49, 7, primes)
assert 11 in fibre(49, 4, primes)

a, b = (0, 2, 2, 2), (1, 1, 1, 3)
assert [moment(a, k) for k in (1, 2)] == [moment(b, k) for k in (1, 2)] == [6, 3]
assert (occupied(a), occupied(b)) == (3, 4)
check_remainder(a)
check_remainder(b)
print(f"{fibre_checks} exact fibre comparisons, 2727 finite remainder checks, and boundary controls passed")

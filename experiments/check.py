"""Exhaustive small matching, divisor and residue checks with exact arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm, prod


def matching(n, m, width):
    """Return distinct offsets in [1, width], or a Hall obstruction."""
    owner = {}

    def augment(d, seen):
        for i in range(d - m % d, width + 1, d):
            if i in seen:
                continue
            seen.add(i)
            if i not in owner or augment(owner[i], seen):
                owner[i] = d
                return True
        return False

    for d in range(n, 0, -1):
        seen = set()
        if not augment(d, seen):
            steps = {d} | {owner[i] for i in seen}
            cover = {j for a in steps for j in range(1, width + 1) if (m + j) % a == 0}
            assert cover == seen and len(cover) < len(steps)
            return None, sorted(steps)
    assert sorted(owner.values()) == list(range(1, n + 1))
    assert all(1 <= j <= width and (m + j) % d == 0 for j, d in owner.items())
    return owner, None


def matching_period(n):
    period = lcm(*range(1, n + 1))
    counts = Counter()
    witness = None
    for m in range(period):
        width = n - 1
        failed = None
        while True:
            assigned, steps = matching(n, m, width)
            if assigned is not None:
                break
            failed = steps
            width += 1
        length = width + 1  # open right endpoint
        if witness is None or length > witness[0]:
            witness = length, m, failed
        counts[length] += 1
    assert sum(counts.values()) == period
    length, m, obstruction = witness
    print(f"n={n:2}  starts={period:5}  max f={length:2}  first m={m:4}  "
          f"Hall witness at length {length - 1}: {obstruction}")


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def reciprocal_sum(values):
    return sum((Fraction(1, j) for j in values), Fraction())


def divisor_check(n, length):
    """Check the unaveraged estimate for each of several peeling depths."""
    for q in range(1, 1501):
        divs = {j for j in range(1, n + 1) if q % j == 0}
        small = {j for j in divs if j <= length}
        large = {p for p in divs if p > length and prime(p)}
        atoms = large | {a * b for a in small for b in small if a * b > length}
        for e in divs - small:
            assert any(e % c == 0 for c in atoms)
        mass = reciprocal_sum(atoms)
        for depth in range(1, 6):
            bound = len(small) * (1 + len(atoms)) ** (depth - 1) + n * mass ** depth
            assert len(divs) <= bound, (q, length, depth)


def residue_check(n, length):
    """Check exact joint hit counts on a period, including d sharing factors."""
    primes = [p for p in range(length + 1, n + 1) if prime(p)]
    for k in range(1, min(3, len(primes)) + 1):
        for subset in combinations(primes, k):
            for d in range(1, n + 1):
                period = d * prod(subset)
                start = d * d + 1
                hits = sum(
                    all((m // d) % p >= p - length for p in subset)
                    for m in range(start, start + period)
                )
                assert hits == d * length ** k, (d, length, subset, hits)


if __name__ == "__main__":
    for size in range(2, 13):
        matching_period(size)
    for row_length in (1, 2, 3, 5, 8, 13):
        divisor_check(100, row_length)
        residue_check(13, row_length)
    print("Divisor and joint residue checks passed.")

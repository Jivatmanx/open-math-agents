"""Exact finite checks for the counting and affine identities in the block note."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb


def iterate(n, steps):
    start = n
    odd = 0
    for _ in range(steps):
        if n % 2:
            n = (3 * n + 1) // 2
            odd += 1
        else:
            n //= 2
    return odd, n, 2**steps * n - 3**odd * start


def stopped_fibres(size, clock):
    fibres = defaultdict(list)
    missed = 0

    def visit(bits, length, odd, numerator):
        nonlocal missed
        if 2**length >= size * 3**odd:
            assert 2**length < 2 * size * 3**odd
            fibres[length, odd, numerator % 3**odd].append((numerator, bits))
        elif length == clock:
            missed += 1
        else:
            visit(bits * 2, length + 1, odd, numerator)
            visit(bits * 2 + 1, length + 1, odd + 1, 3 * numerator + 2**length)

    visit(0, 0, 0, 0)
    return fibres, missed


def check_stops(size, clock):
    fibres, missed = stopped_fibres(size, clock)
    clipped_mass = size * missed
    partition_mass = missed
    high_residues = defaultdict(set)
    grade_at_length = {}
    for (length, odd, residue), representatives in fibres.items():
        assert grade_at_length.setdefault(length, odd) == odd
        denominator = 3**odd
        weight = 2 ** (clock - length)
        representatives.sort()
        partition_mass += weight * len(representatives)
        charge = size
        previous = None
        for numerator, bits in representatives:
            start = (-numerator * pow(denominator, -1, 2**length)) % 2**length
            assert iterate(start, length) == (odd, (denominator * start + numerator) // 2**length, numerator)
            if previous is not None:
                delta, remainder = divmod(numerator - previous, denominator)
                assert remainder == 0 and delta > 0
                for lift in (start, start + 2**length):
                    assert iterate(lift, length)[:2] == iterate(lift + delta, length)[:2]
                charge += min(size, delta)
            previous = numerator
            for suffix_len in range(1, length + 1):
                suffix_odd = (bits % 2**suffix_len).bit_count()
                assert 3**suffix_odd <= 2**suffix_len
                if 8 * suffix_odd > 5 * suffix_len:
                    high_residues[length, odd, suffix_len].add(residue)
        span = (representatives[-1][0] - representatives[0][0]) // denominator
        assert charge <= size + span
        clipped_mass += charge * weight
    assert partition_mass == 2**clock
    for (_, odd, suffix_len), occupied in high_residues.items():
        possible = sum(
            comb(suffix_len, j) * 3 ** (odd - j)
            for j in range(suffix_len + 1)
            if j <= odd and 8 * j > 5 * suffix_len
        )
        assert len(occupied) <= possible
    return Fraction(clipped_mass, 2**clock)


def check_classes(size, clock):
    period = 2**clock
    labels = [iterate(x, clock)[:2] for x in range(period + size)]
    counts = Counter(labels[:size])
    class_mass = 0
    for x in range(period):
        class_mass += len(counts)
        left = labels[x]
        counts[left] -= 1
        if counts[left] == 0:
            del counts[left]
        counts[labels[x + size]] += 1
    next_position = {}
    sibling_mass = 0
    for x in reversed(range(len(labels))):
        next_with_label = next_position.get(labels[x], x + size)
        if x < period:
            sibling_mass += min(size, next_with_label - x)
        next_position[labels[x]] = x
    assert sibling_mass == class_mass
    return Fraction(class_mass, period)


def check_sorted_offsets():
    for start in range(0, 640, 3):
        for size in (3, 11, 21):
            for clock in (3, 9, 15):
                states = sorted((*iterate(start + i, clock), i) for i in range(size))
                total_gap = 0
                for low, high in zip(states, states[1:]):
                    q, y, u, i = low
                    r, z, v, j = high
                    gap = r - q
                    total_gap += gap
                    mul = 3**gap
                    assert abs(z - mul * y) * 2**clock <= mul * (size * 3**q + u + v)
                    assert ((z - mul * y) * 2**clock) == 3**r * (j - i) + v - mul * u
                assert total_gap == states[-1][0] - states[0][0]


if __name__ == "__main__":
    for block, depth in ((2, 12), (4, 14), (9, 16), (17, 16), (33, 16), (63, 15)):
        actual = check_classes(block, depth)
        bound = check_stops(block, depth)
        assert actual <= bound
        print(f"D={block:2} M={depth}: E[K]={actual}, stopped upper bound={bound}")
    check_sorted_offsets()
    print("All finite checks passed.")

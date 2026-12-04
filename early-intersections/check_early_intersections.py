"""Exact finite checks for the two-clock Collatz intersection theorem."""

from fractions import Fraction


def path(start, length):
    x, odds = start, 0
    result = [(x, odds)]
    for _ in range(length):
        if x & 1:
            x = (3*x + 1) // 2
            odds += 1
        else:
            x //= 2
        result.append((x, odds))
    return result


def power_gap_table():
    hits = []
    for b in range(1, 256):
        power = 3**b
        a = power.bit_length()
        assert 2**(a-1) <= power < 2**a
        assert (2**(a+1)-power)*2**b >= 2*power
        if (2**a-power)*2**b < 2*power:
            hits.append((a, b))
    assert hits == [(2, 1), (5, 3), (8, 5)]
    assert 2*512**14 <= 2**256 and 257**14 < 2*256**14
    return hits


def actual_intersections(max_bits):
    exceptional, shell_counts = [], []
    for h in range(max_bits + 1):
        disjoint = no_counted = 0
        prev = path(2**h, h)
        for n in range(2**h, 2**(h+1)):
            following = path(n + 1, h)
            earlier = {}
            for j, (value, odds) in enumerate(prev):
                earlier.setdefault(value, []).append((j, odds))
            intersect = counted = False
            for k, (value, odds) in enumerate(following):
                for j, prior_odds in earlier.get(value, ()):
                    intersect = True
                    if (j, prior_odds) == (k, odds):
                        counted = True
                    else:
                        exceptional.append((n, j, k, prior_odds, odds, value))
            disjoint += not intersect
            no_counted += not counted
            prev = following
        assert no_counted - disjoint == (2 if h == 2 else 0)
        shell_counts.append((h, disjoint, no_counted))
    assert exceptional == [(4, 0, 2, 0, 1, 4), (5, 0, 2, 0, 1, 5)]
    return exceptional, shell_counts


def witness_band(clock):
    even_cap = next(e for e in range(clock + 1) if 3**(clock-e) <= 2**clock)
    separated = min(
        (Fraction(max(2**a, 3**b), min(2**a, 3**b)), a, b)
        for b in range(clock + 1) for a in range(clock + 1) if a or b
    )
    return even_cap, separated


def raw_path(start, length):
    value, odds = start, 0
    result = [(value, odds)]
    for _ in range(length):
        if value % 2:
            value = 3*value + 1
            odds += 1
        else:
            value //= 2
        result.append((value, odds))
    return result


def raw_small_cases():
    every_bad_start = []
    bad_at_digit_horizon = []
    details = []
    for h in range(18):
        stop = h+3
        previous = raw_path(2**h, stop)
        for n in range(2**h, 2**(h+1)):
            following = raw_path(n+1, stop)
            by_value = {}
            for j, (value, count) in enumerate(previous):
                by_value.setdefault(value, []).append((j, count))
            hits = [
                (j, k, value) for k, (value, count) in enumerate(following)
                for j, first_count in by_value.get(value, ())
                if (j, first_count) != (k, count)
            ]
            if hits:
                every_bad_start.append(n)
                details.extend((n, *item) for item in hits)
            if any(max(j,k) <= h for j,k,_ in hits):
                bad_at_digit_horizon.append(n)
            previous = following
    assert every_bad_start == [1, 4, 5]
    assert not bad_at_digit_horizon and len(details) == 11
    return every_bad_start, details


def sparse_and_ratio_checks():
    for n in range(2**13):
        a, b = path(n,13)[-1], path(n+1,13)[-1]
        assert max(a[1],b[1]) > 3 or a == b
    for r in range(4,16):
        # A power of two larger than 2^(2r+1) is farther from 3^b than a factor two.
        gap = min(Fraction(max(2**a,3**b),min(2**a,3**b))
                  for a in range(2*r+2) for b in range(r+1) if a or b)
        error = Fraction(16,4**r)
        ceiling = (1+min(Fraction(1,64), error))/(1-error)
        assert ceiling < gap
    assert 4**16 > 16*(2*3**16+1)
    assert Fraction(65,64)*25/(25-Fraction(19,8)) < Fraction(9,8)
    for s in range(3,102,2):
        n = (8*2**s-4)//3
        h = n.bit_length()-1
        assert h == s+1
        assert raw_path(n,h+1)[-1][0] == raw_path(n+1,h+4)[-1][0] == 4


if __name__ == "__main__":
    print("One-sided power gaps:", power_gap_table())
    events, counts = actual_intersections(16)
    print("Unequal clock or count, all 131071 adjacent starts:", events)
    print("H, disjoint, no counted meeting:", [counts[i] for i in (2, 4, 8, 12, 16)])
    e, (apart, a, b) = witness_band(70)
    assert e == 26 and (a, b) == (65, 41)
    assert apart > Fraction(1011,1000)
    assert Fraction(2**70+2**26, 2**70)*Fraction(100,99) < apart
    assert path(81,8)[8] == (80,5)
    print("At 70 steps the equal-slope displacement is below", 2**e)
    print("The closest unequal slope ratio is", apart, "at", (a,b))
    print("Beyond the digit clock, 81 reaches 80 in eight shortcut steps.")
    sparse_and_ratio_checks()
    bad, raw_details = raw_small_cases()
    print("Ordinary H+3 exceptional starts below 2^18:", bad, "with", len(raw_details), "clock pairs.")
    print("Checked all 8192 sparse-prefix cylinders, all finite ratio guards, and 50 sharpness examples.")

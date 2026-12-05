"""Exact finite checks for the post-rise source and clock theorems."""


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def run(x, t):
    odds = 0
    for _ in range(t):
        odds += x & 1
        x = step(x)
    return x, odds


def six_seeds():
    for d in range(78, 84):
        x = -(3**d + 1)
        odds = clock = 0
        while x != -1 and clock < 569:
            odds += x & 1
            x = step(x)
            clock += 1
        assert (x, clock, odds + d) == (-1, 569, 359)
        for e in (571, 572, 600, 2048):
            upper = 3**d * (2**(e - 2) - 1) - 1
            lower = 2**(e - 212) - 1
            assert run(upper, 569)[0] == run(lower, 359)[0] == 3**359 * 2**(e - 571) - 1
        print(f"d={d}: first signed hit at {clock}, odd departures {odds}")
    for h in range(138, 1001):
        d = 78 + (3 - h) % 6
        ell = h + 1 + d
        assert ell % 6 == 4 and 2**ell <= 12 * 3**h


def binary_classes():
    for s in range(1, 13):
        modulus = 1 << (s + 3)
        for parity in (0, 1):
            values = {pow(3, 2 * t + parity, modulus) for t in range(1 << s)}
            assert values == set(range(3**parity, modulus, 8))
    for s in range(65):
        for n in (1, 2, 5, 17):
            h = (1 << (s + 2)) * n
            assert normalized_residue(h, s + 4) == 1
        for w in (1, 9, 129):
            v = 1 + (w << (s + 4))
            lower, upper = {v}, {9*v + 1}
            x, y = v, 9*v + 1
            for _ in range(s):
                x, y = step(x), step(y)
                lower.add(x)
                upper.add(y)
            assert lower.isdisjoint(upper)
    print("Parity-class permutations checked for s=1..12; independent clock windows s=0..64.")


def normalized_residue(h, bits):
    """(9**(3**h)-1)/8 modulo 2**bits, without constructing the full start."""
    exponent = pow(3, h, 1 << bits)
    return (pow(9, exponent, 1 << (bits + 3)) - 1) // 8


def balanced_contact(h, limit):
    lower = normalized_residue(h, limit)
    upper = 9 * lower + 1
    gap = 2
    for clock in range(limit + 1):
        if upper == lower:
            return clock if gap == 0 else None
        gap += (upper & 1) - (lower & 1)
        lower, upper = step(lower), step(upper)
    return None


def prefix_survey():
    for h, t, r, end, upper_count in (
            (9, 7, 59, 38, 2), (8, 8, 33, 11, 2), (33, 8, 219, 209, 3)):
        assert normalized_residue(h, t) == r
        assert run(r, t) == (end, upper_count + 2)
        assert run(9 * r + 1, t) == (end, upper_count)
    stops = [balanced_contact(h, 1024) for h in range(11, 1025)]
    assert stops[0] == 395
    for deadline in (16, 64, 256, 1024):
        found = sum(t is not None and t <= deadline for t in stops)
        print(f"Adjacent equal-state, equal-grade certificates H=11..1024, "
              f"phase <= {deadline}: {found}/{len(stops)}")


def offered_at_150():
    h, t, shift = 150, 11317, 106
    # The smaller Mersenne index is 3**h+1-shift. Work modulo 8*2**t
    # before dividing the power minus one by eight.
    K = 3**h + 1 - shift
    residue = (pow(9, K, 8 << t) - 1) // 8
    stride = 9**shift
    upper = stride * residue + (stride - 1) // 8
    assert upper % (1 << t) == (pow(9, K + shift, 8 << t) - 1) // 8
    lower = residue
    p = q = 0
    for clock in range(t):
        assert upper != lower or p + 2*shift != q
        p += upper & 1
        q += lower & 1
        upper, lower = step(upper), step(lower)
    assert upper == lower and (p, q) == (5601, 5813)
    # A second check uses 12-bit affine blocks on a different lift.
    w = 1009
    lo = residue + (w << t)
    hi = stride * lo + (stride - 1) // 8
    table = [run(i, 12) for i in range(4096)]

    def replay(x):
        count = 0
        blocks, tail = divmod(t, 12)
        for _ in range(blocks):
            off, c = table[x & 4095]
            x = 3**c * (x >> 12) + off
            count += c
        x, c = run(x, tail)
        return x, count + c

    assert replay(lo) == (lower + 3**q * w, q)
    assert replay(hi) == (lower + 3**q * w, p)
    print("H=150, d=81, ell=232: first balanced phase 11317; 5601 upper / 5813 lower odds.")


def first_hit(x, bits, lookup, limit):
    """Use exact affine blocks. No intermediate 1 can occur before a block end
    when its initial state is at least 2**bits, since T(y) >= y/2."""
    clock = odds = 0
    size = len(lookup)
    while x >= size and clock + bits <= limit:
        multiplier, offset, count = lookup[x & (size - 1)]
        x = multiplier * (x >> bits) + offset
        clock += bits
        odds += count
    while x != 1 and clock < limit:
        odds += x & 1
        x = step(x)
        clock += 1
    if x != 1:
        raise RuntimeError("first-hit replay limit exhausted")
    return clock, odds


def concrete_replay():
    bits = 14
    lookup = []
    for residue in range(1 << bits):
        end, count = run(residue, bits)
        lookup.append((3**count, end, count))
    for n in (1, 2, 3, 31, 2**bits, 3**61 - 1, 2**409 + 171):
        t, odds = first_hit(n, bits, lookup, 10000)
        assert run(n, t) == (1, odds)
        if t:
            assert run(n, t - 1)[0] == 2
    for h in (8, 9, 10, 11):
        e = 2 + 2 * 3**h
        v = (9**(3**h) - 1) // 8
        low = first_hit(v, bits, lookup, 16 * e)
        high = first_hit(9 * v + 1, bits, lookup, 16 * e)
        print(f"H={h}, e={e}, first hits (clock, odds) from V {low}, from 9V+1 {high}")


if __name__ == "__main__":
    six_seeds()
    binary_classes()
    prefix_survey()
    offered_at_150()
    concrete_replay()

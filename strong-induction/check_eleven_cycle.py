"""Exact certificates for switching Collatz witnesses at k = 7 (mod 2^48).

Run with Python 3, without -O. T acts on signed integers in the seed checks.
No orbit of length proportional to 2^48, and no conjectural termination test,
is needed for the infinite class.
"""

from collections import namedtuple


Match = namedtuple("Match", "phase shift clock odds word")
MATCHES = {
    "A": Match(-34, 0, 41, 21, "OEOOO OEEOE EOOOO OOOOE OEOEE EEEEO EEOEO EOEEE O"),
    "B": Match(-34, 1, 41, 20, "OOOOO OOEEE EOOEO OEEEE OOOOE EOEEE EOOEE EOEEE O"),
    "C": Match(-61, 0, 41, 21, "EOOOE OOEEE OEOOE OOEOE OEOOO OEEEE EOOEO EOEEE O"),
    "D": Match(-136, -1, 50, 26, "OEOEE OOOEO OEOOO OOOEE OOOOE EEOEO EOEEE OEEOO OEEEE OEEEO"),
    "E": Match(-136, 3, 41, 18, "OEOEO OEEOE OEEOO EOOEO EEOEO OEOEE EEOEE EOEEE O"),
}
HIGH = ("OOEOE EOOEO OOOEE EEOEO OOEEO EOEEO OEOOE EEOOE EOOEO EEOEE").replace(" ", "")
CYCLE = (-34, -17, -25, -37, -55, -82, -41, -61, -91, -136, -68)
SEEDS = {  # h: (first clock to -34, odd departures to that clock)
    4: (2, 1), 11: (17, 6), 14: (39, 18), 18: (62, 30),
    26: (154, 83), 29: (157, 83), 42: (254, 136), 64: (360, 189),
    65: (361, 189), 491: (2540, 1295), 1406: (6804, 3408),
    3279: (15887, 7957),
}
ROW = {  # k mod 42: (h, match, C), where 7*N = 11*k+C
    9: (42, "C", 265), 11: (26, "E", 173), 15: (26, "D", 129),
    23: (14, "E", 83), 29: (18, "C", 87), 39: (14, "B", 75),
    17: (18, "A", 93), 27: (14, "D", 39),
    1: (4, "B", 3), 3: (3279, "E", 23690), 5: (11, "C", 36),
    7: (64, "B", 441), 13: (491, "C", 3518), 19: (1406, "C", 10123),
    21: (65, "B", 448), 25: (29, "E", 194), 31: (4, "D", -33),
    33: (64, "E", 449), 35: (11, "A", 42), 37: (64, "D", 405),
    41: (29, "B", 186),
}


def step(n):
    return (3*n+1) >> 1 if n & 1 else n >> 1


def run(n, clock):
    odds = 0
    for _ in range(clock):
        odds += n & 1
        n = step(n)
    return n, odds


def word(n, clock):
    result = []
    for _ in range(clock):
        result.append("O" if n & 1 else "E")
        n = step(n)
    return "".join(result)


def first_target(n, target, limit):
    odds = 0
    for t in range(limit+1):
        if n == target:
            return t, odds
        odds += n & 1
        n = step(n)
    raise AssertionError(("target missed within clock bound", target, limit))


def cycle_tests():
    assert tuple(map(step, CYCLE)) == CYCLE[1:] + CYCLE[:1]
    assert word(-34, 11) == "EOOOOEOOOEE"
    for h, expected in SEEDS.items():
        assert first_target(2 - (3 << h), -34, expected[0]) == expected
    assert word(3**7, 50) == HIGH
    for phase, d, clock, odds, expected in MATCHES.values():
        y = 3**(7+d) + phase
        upper, p = run(3**7, clock)
        assert (upper, p) == ((11, 21) if clock == 41 else (2, 25))
        assert run(y, clock) == (upper, odds)
        assert word(y, clock) == expected.replace(" ", "")
        assert p == odds+d
        for v in (1, 3, 18):
            scale = 1+(v << 50)
            lifted_high = run(3**7*scale, clock)
            lifted_y = run(3**(7+d)*scale+phase, clock)
            assert lifted_high == (lifted_y[0], p) and lifted_y[1] == odds


def row_parameters(h, match):
    a, q = SEEDS[h]
    phase_clock = CYCLE.index(match.phase)
    phase, phase_odds = run(-34, phase_clock)
    assert phase == match.phase
    return a+phase_clock, q+phase_odds


def rank(k, row):
    h, name, c = row
    match = MATCHES[name]
    i, q = row_parameters(h, match)
    laps, rem = divmod(k+match.shift-1-q, 7)
    assert rem == 0 and laps >= 0
    n = i+11*laps
    assert c == 7*i+11*(match.shift-1-q)
    assert 7*n == 11*k+c
    assert n-h >= 4 and (n-h) % 6 == (2 if h % 2 else 4)
    assert 0 < 2*k-1-n and 7*(2*k-1-n) == 3*k-7-c
    return n


def table_tests():
    assert set(ROW) == set(range(1, 42, 2))
    covered = set()
    for h in (14, 18, 26, 42):
        for match in MATCHES.values():
            i, q = row_parameters(h, match)
            eta = 2 if h % 2 else 4
            residue = (1+q-match.shift+7*(i-h-eta)) % 42
            if residue % 2:
                covered.add(residue)
    assert covered == {9, 11, 15, 17, 23, 27, 29, 39}
    assert [((1 << m)+7) % 42 for m in range(48, 54)] == [29, 9, 11, 15, 23, 39]
    assert pow(3, 1 << 48, 1 << 50) == 1
    for residue, row in ROW.items():
        h, name, c = row
        i, q = row_parameters(h, MATCHES[name])
        assert c <= 23690 and i <= 15896 and q <= 7964 and h <= 3279
        # This congruence is the integrality and eligibility condition for
        # every k in the row; increasing k by 42 adds 66 to N.
        assert (11*residue+c-7*(h+(2 if h%2 else 4))) % 42 == 0
        for n in range(1, 43):
            k = 7+(n << 48)
            if k % 42 == residue:
                rank(k, row)
                assert pow(3, k-7, 1 << 50) == 1
        # Independently replay the lower arm and affinely lifted upper
        # at a manageable k with this mod-42 residue. Its dyadic class
        # is not needed for these two calculations.
        k = 8400+residue
        n = rank(k, row)
        u = ((1 << n)-(1 << h))//3
        match = MATCHES[name]
        assert u % 3 == 2 and first_target(u, 1, n)[0] == n
        assert run(9*u+2, n) == (3**(k+match.shift)+match.phase, k+match.shift-1)
    for m in range(48, 513):
        k = (1 << m)+7
        rank(k, ROW[k%42])


def special_tests():
    for k in range(7, 404, 4):
        n = 3*(k+1)//2
        u = ((1 << n)-4)//3
        assert u % 3 == 2 and first_target(u, 1, n)[0] == n
        assert run(9*u+2, n) == (9*3**k-10, 2*n//3)
        assert 2*k-1-n == (k-5)//2
    k = 88519
    x = 3**k
    y = 9*x-10
    for _ in range(76):
        assert x != y
        x, y = step(x), step(y)
    assert x == y and run(3**k, 76) == (x, 41) and run(9*3**k-10, 76) == (x, 39)
    assert pow(3, 1 << 74, 1 << 76) == 1 and 3**41 == 9*3**39
    assert first_target(3**7, 1, 51)[0] == 51
    assert first_target(9*3**7-10, 1, 70)[0] == 70
    u = ((1 << 8)-(1 << 4))//3
    assert u == 80 and u%3 == 2 and first_target(u, 1, 8)[0] == 8 < 13
    assert run(9*u+2, 22)[0] == run(3**7, 41)[0] == run(9*(1 << 13)+2, 54)[0] == 11


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so every certificate is checked.")
    cycle_tests()
    table_tests()
    special_tests()
    print("Verified 12 signed seed paths, 5 parity-word mergers and all 21 residue certificates.")
    print("Checked all four original seeds, every m from 48 through 512, k=7 and k=88519.")

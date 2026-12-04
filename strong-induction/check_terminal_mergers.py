"""Exact Collatz merger and shorter-witness checks. No third-party packages."""

from array import array
from math import comb


def shortcut(x):
    return (3*x + 1)//2 if x % 2 else x//2


def counted(x, steps):
    odd = 0
    for _ in range(steps):
        odd += x % 2
        x = shortcut(x)
    return x, odd


def first_hit(x):
    steps = 0
    while x != 1:
        assert steps < 10000
        x = shortcut(x)
        steps += 1
    return steps


def fixed_inputs():
    for j in range(2048):
        z, u = 96*j + 23, 108*j + 26
        assert z % 3 == u % 3 == 2
        assert counted(z, 5)[0] == counted(u, 2)[0] == 81*j + 20
        assert counted(9*z + 2, 3)[0] == 9*u + 2
        assert first_hit(z) == first_hit(u) + 3
    assert first_hit(119) == 23 and first_hit(1073) == 18
    assert first_hit(134) == 20
    for w in range(2, 301, 3):
        for j in range(16):
            x = 9*3**j*w + 2
            assert counted(9*4**j*w + 2, 2*j)[0] == x
            assert shortcut(2*x - 3) == 3*x - 4 and shortcut(2*x) == x


def ternary_detour():
    r = 971065213403703950
    c = 758516577961482728
    m0 = 319575546264677795
    period = 2*3**37
    modulus = 3**38
    assert r % 3 == 2 and m0 % 2 == 1
    assert counted(r, 59) == (c, 37)
    assert counted(9*r + 2, 43) == (820023 + (c << 16), 35)
    assert counted(820023, 283) == (1, 166) and counted(2, 329) == (1, 164)
    assert pow(2, m0 - 62, modulus) == c and pow(2, period, modulus) == 1
    for v in range(64):
        u = r + (3*v << 59)
        endpoint = c + modulus*v
        assert counted(u, 59) == (endpoint, 37)
        assert counted(9*u + 2, 43) == (820023 + (endpoint << 16), 35)
        left = counted(820023 + (v << 283), 283)[0]
        right = counted(2 + (9*v << 329), 329)[0]
        assert left == right


def cylinder_counts(horizons):
    """Count entire binary periods using both the endpoint and its odd count."""
    land, odds = array("Q", [0]), bytearray(1)
    for h in range(1, max(horizons) + 1):
        half = len(land)
        size = 2*half
        next_land, next_odds = array("Q", [0])*size, bytearray(size)
        powers = [3**q for q in range(h + 2)]
        for r in range(half):
            for j, x in ((r, land[r]), (r + half, land[r] + powers[odds[r]])):
                next_land[j] = shortcut(x)
                next_odds[j] = odds[r] + x % 2
        land, odds = next_land, next_odds
        if h not in horizons:
            continue
        def meets(r, scale, offset, grade):
            quot, s = divmod(scale*r + offset, size)
            return (odds[r] == odds[s] + grade
                    and land[r] == land[s] + powers[odds[s]]*quot)
        directed = sum(meets(r, 9, 2, 2) for r in range(size))
        powers_three = sum(meets(r, 1, 1, 0) for r in range(size) if r % 8 in (1, 3))
        shorter = sum(meets(r, 27, 26, 3) for r in range(0, size, 8))
        walk_survivors = comb(h, (h + 1)//2) + comb(h, (h + 2)//2)
        assert size - directed >= walk_survivors
        if h <= 12:
            for r in range(size):
                assert counted(r, h) == (land[r], odds[r])
                assert meets(r, 9, 2, 2) == (
                    counted(9*r + 2, h) == (land[r], odds[r] - 2))
        print(h, (directed, size), (powers_three, size//4), (shorter, size//8), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    fixed_inputs()
    ternary_detour()
    print("Fixed inputs and the ternary certificate passed.", flush=True)
    print("t, directed classes, power-exponent classes, shorter-witness exponent classes")
    cylinder_counts([8, 12, 16, 20])

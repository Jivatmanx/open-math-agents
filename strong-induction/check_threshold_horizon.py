"""Verify the finite base constant in the all-exponent recovery bound."""

BASE = 2**17


def shortcut(n):
    return (3*n+1)//2 if n % 2 else n//2


def first_arrival(n):
    steps = 0
    while n != 1:
        if n % 2:
            n = 3*n+1
        twos = (n & -n).bit_length()-1
        n >>= twos
        steps += twos
    return steps


def check_horizon():
    maximum = 0
    for n in range(1, BASE+1):
        maximum = max(maximum, first_arrival(n))
    assert maximum == 223
    assert first_arrival(106239) == maximum

    # Independent forward check at clock 222. All starts must have already
    # visited 1 or be at 2, one step from 1. The eight-step lift is exact.
    table = []
    for residue in range(256):
        x, odds = residue, 0
        for _ in range(8):
            odds += x % 2
            x = shortcut(x)
        table.append((3**odds, x))
    for n in range(1, BASE+1):
        x = n
        for _ in range(27):
            slope, endpoint = table[x & 255]
            x = (x >> 8)*slope+endpoint
        for _ in range(6):
            x = shortcut(x)
        assert x in (1, 2)
    return maximum


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run standard Python with assertions enabled.")
    assert (3*BASE+1)**3113 < 2**4934 * BASE**3113
    assert 485*3113 - 306*4934 == 1
    print(f"All {BASE} positive base inputs reached 1 within {check_horizon()} shortcuts.")

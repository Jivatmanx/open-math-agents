"""Exact replay for the obstruction family e = 2 + 2*3**H (Python 3)."""


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def trace(x, clock):
    word = []
    for _ in range(clock):
        word.append("O" if x & 1 else "E")
        x = step(x)
    return x, "".join(word)


def common_word(x, y, upper, lower, value):
    assert trace(x, len(upper)) == (value, upper)
    assert trace(y, len(lower)) == (value, lower)


def source_residue(h, d, t):
    # Euler's period 2**(t-1) is sufficient for the outer power of three.
    mod = 1 << t
    exponent = (2 + 2 * pow(3, h, mod // 2) - d) % (mod // 2)
    return pow(3, exponent, mod)


def verify_lifts():
    common_word(3**56 - 1, 3**50 - 1, "EEEEEOOEOOEEEEEEEOEOEEEEEOEEEEEO",
                "EEEOEOOEOOOEOEEOOEEOEEEEOOEEOOEE", 799466813982583695245)
    common_word(27 * 499 - 1, 498, "EEEEEOEEEO", "EOEOOEOOEE", 119)
    common_word(27 * 771 - 1, 770, "EEEEOEEEEEO", "EOEOEOEOOEE", 92)
    for start, period, d, t, residue in (
            (3, 2**27, 6, 32, 3500008393),
            (9, 96, 3, 10, 499),
            (8, 192, 3, 11, 771)):
        for n in range(513):
            assert source_residue(start + n * period, d, t) == residue
        for v in (0, 1, 17, 2**32 + 1):
            R = residue + (v << t)
            u, uw = trace(3**d * R - 1, t)
            l, lw = trace(R - 1, t)
            assert u == l and lw.count("O") - uw.count("O") == d
    for h in range(1, 129):
        scale = 3**(h + 1)
        assert pow(4, 3**h, 9 * scale) == 1 + 7 * scale
    print("Three parity certificates; 513 modular lifts per class; unit H=1..128.")


def forward_path(x, limit):
    """Include the first 1. Fail explicitly if the finite replay is exhausted."""
    for clock in range(limit + 1):
        yield clock, x
        if x == 1:
            return
        x = step(x)
    raise RuntimeError("replay limit exhausted")


def offered_contact(h):
    e = 2 + 2 * 3**h
    M = 2**e - 1
    q = M // 3
    u, remainder = divmod(2**(e - 2) - 1, 3**(h + 1))
    assert remainder == 0 and u % 9 == 7 and 128 * u < q
    assert q == 4 * 3**h * u + 1
    limit = 100 * e + 10000
    certified = {}
    exponents = []
    for ell in range(4, (12 * 3**h).bit_length(), 6):
        z = 2**ell * u - 1
        b = z // 3
        assert z == 3 * b and b % 6 == 1 and b < q
        assert trace(b, ell)[0] == u
        start = 3**ell * u - 1
        assert trace(z, ell)[0] == start
        exponents.append(ell)
        for clock, x in forward_path(start, limit):
            certified.setdefault(x, (ell, clock))
    high = 3**e - 1
    assert trace(M, e)[0] == high
    assert trace(2**(e - 1) - 1, e + 1)[0] == trace(high, 2)[0] == high // 4
    for later, x in forward_path(high, limit):
        if later and x in certified:
            ell, lower = certified[x]
            assert trace(M, e + later)[0] == trace(3**ell * u - 1, lower)[0] == x
            label = str(x) if x.bit_length() <= 64 else f"{x.bit_length()}-bit integer"
            print(f"H={h}, e={e}, offered={exponents}, source ell={ell}, "
                  f"clock from M={e + later}, clock from source={lower}, meeting={label}")
            return
    raise RuntimeError("no contact with a certified path")


if __name__ == "__main__":
    verify_lifts()
    for h in range(4, 8):
        offered_contact(h)

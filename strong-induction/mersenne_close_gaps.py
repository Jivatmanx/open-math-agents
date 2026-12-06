"""Exact close-gap witnesses for the Collatz Mersenne family.

Put M_j=2**j-1, h=2+2*3**H, q=M_h/3, K=h/2, X_j=(9**j-1)/8.
For H>=2, m=h-4 is 16 mod 18. Set a=M_m/3 and b=(2*a-1)/3.
Since 2**m=7 mod 27, a=2 mod 9. Also a is odd. Thus b=7 mod 12,
0<b<q, T(b)=a, and T(a)=2**(m-1). Once b is reached its licensed
tripling gives 3*b; T**2(3*b)=M_(m-1).

For every positive j, the first j steps from M_j are odd and land at
3**j-1. For j even the next three steps are EEE and land at X_(j/2).
For j odd they are EOE and land at X_((j+1)/2). These identities root
X_(K-2) and M_m. For even j>=4, the rooted M_(j-1) is 7 mod 12.
Its licensed tripling and T**3(3*M_(j-1))=T**2(M_(j-2)) give the
next lower even tower. Thus every positive X_(K-d), d>=2, is rooted
under the prior at 7 mod 12 cofactors below q.

The finite replay only constructs residues. If the lower representative
u is replaced by u+2**t*z, its companion 9**d*u+X_d gains 9**d*2**t*z.
The first t parity bits of each are preserved. Equality at clock t lifts
because the lower arm has 2*d more odd departures. The exponent period
2**(t-2) in H suffices by LTE for H of fixed parity and t>=3.

At H=99769 gap two meets at t=158. From 3*q the route to X_K costs
h+3 steps. From 3*b the route through M_(h-5) to X_(K-2) costs h steps.
This gives T**(h+161)(3*q)=T**(h+158)(3*b) on the lifted H progression.
"""


def require(test, message):
    if not test:
        raise ValueError(message)


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def advance(x, steps):
    for _ in range(steps):
        x = step(x)
    return x


def order_two(x):
    require(x > 0, "insufficient precision for valuation")
    return (x & -x).bit_length() - 1


def tower(j):
    return (1 << j) - 1


def check_source():
    require(pow(2, 18, 27) == 1 and pow(2, 16, 27) == 7,
            "wrong power residue for the uniform source")
    # H=2 gives the smallest case of the algebraic construction above.
    h = 2 + 2 * 3**2
    m = h - 4
    a = tower(m) // 3
    b = (2 * a - 1) // 3
    require(b % 12 == 7 and 0 < b < tower(h) // 3, "unlicensed source")
    require(step(b) == a and step(a) == 1 << (m - 1), "incorrect lower arm")
    require(advance(3 * b, 2) == tower(m - 1), "incorrect upper arm")
    require(advance(3 * b, h) == (3**m - 1) // 8 and
            advance(tower(h), h + 3) == (3**h - 1) // 8, "wrong raw clocks")
    for j in range(m, 1, -2):
        x = (3**j - 1) // 8
        require(advance(tower(j - 1), j + 2) == advance(tower(j), j + 3) == x,
                "odd and even towers failed to meet")
        if j >= 4:
            require(tower(j - 1) % 12 == 7 and
                    advance(3 * tower(j - 1), 3) == advance(tower(j - 2), 2),
                    "invalid downward license")


def close_gap(H, gap, clock, expected_counts):
    modulus = 1 << clock
    K = 1 + pow(3, H, modulus)
    power = pow(9, (K - gap) % modulus, 8 * modulus)
    lower = (power - 1) // 8
    high = 9**gap * lower + (9**gap - 1) // 8
    high_odds = low_odds = 0
    for i in range(1, clock + 1):
        high_odds += high % 2
        low_odds += lower % 2
        high, lower = step(high), step(lower)
        if high == lower and low_odds == high_odds + 2 * gap:
            require(i == clock, "this gap has an earlier balanced meeting")
            require((high_odds, low_odds) == expected_counts, "wrong odd counts")
            return high_odds, low_odds, lower
    raise ValueError("missing balanced meeting")


def main():
    check_source()
    H = 99_769
    mod = 1 << 32
    h = 2 + 2 * pow(3, H, mod)
    r = order_two((pow(3, h + 2, mod) + 1111) % mod)
    s = order_two((pow(3, h + 3, mod) + 3333 + (1 << r)) % mod) - r
    require((r, s) == (12, 1), "unexpected exit depths")
    print(f"H={H}, r={r}, s={s}, original deadline={H**2+r-3}")
    for gap, clock, expected in [(1, 117, (59, 61)), (2, 158, (76, 80)),
                                 (3, 158, (76, 82))]:
        hi, lo, endpoint = close_gap(H, gap, clock, expected)
        print(f"gap={gap}, clock={clock}, odds=({hi},{lo}), "
              f"representative endpoint={endpoint}")


if __name__ == "__main__":
    main()

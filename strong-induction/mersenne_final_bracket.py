"""Signed comparisons for the ORIGINAL Mersenne target.

For H >= 3 set h=2+2*3**H, K=h/2, q=(2**h-1)/3 and X_j=(9**j-1)/8.
In each row the condition r=v2(X_K+c) >= r0 is exactly the indicated
congruence on H. Every larger exact r occurs for arbitrarily large H.

Put w=(X_K+c)/2**r and V=3**(r-E)*w, where E is the even departure
count from -c to -1. At clock r the target and the two earlier paths are
V-1, 3*V-1 and V/3-1. The target meets one of them two steps later and
the adjusted odd counts agree. The earlier positive paths are certified
under the ORIGINAL numerical q prior, even when only b=7 mod 12 is used:
128*(2**(h-2*d)-1)<q for d>=5, and this Mersenne start reaches X_(K-d).

At a signed reference the k-th earlier seed is the rational
y = (1-8*c-9**k)/(8*9**k). On changing the target from -c to X_K,
the earlier seed changes by 2**r*w/9**k. Rationals with odd denominator
have an unambiguous parity. For i<=r, every lift has the same departure
bits and its endpoint changes by 2**(r-i)*3**(p_i-2*k)*w.

No earlier normalized index meets with balanced counts through clock r.
Indeed a balanced meeting cancels the two lift increments and forces a
signed meeting. Any such signed visitor must enter -1 with grade zero.
The checker excludes that for every gap. At r+1 the target departs evenly
from V-1. For a balanced hit the previous signed visitor state must be -1
for an even departure, or -2/3 for an odd one. The former would already
have been a balanced hit at r. The latter is excluded by the same finite
replay. Thus the first balanced clock is exactly r+2.

Optional strengthening for independent clocks. If h>=3*(r+1)+8, an
ordinary meeting with both clocks <=r+1 would also have been balanced at
equal clocks. For a clock t and odd count p, write
8*2**t*T**t(X_j) = 3**(2*j+p)+e, with |e| <= 8*3**t by the affine
shortcut formula. At L=max(a,b), the target stays above 5*3**L by simple
halving, so both leading 3-exponents must be >= L+3. On clearing to
2**L the two remainders differ by at most 16*3**L < 3**(L+3), forcing
equality of the leading terms, then equal clocks and grades. For any
specified r, the size condition holds for arbitrarily large actual H.

Run with Python 3. No third-party packages are needed.
"""

from dataclasses import dataclass
from fractions import Fraction


def require(ok, message):
    if not ok:
        raise ValueError(message)


def step(x):
    if x.numerator % 2:
        return (3 * x + 1) / 2
    return x / 2


@dataclass(frozen=True)
class Trace:
    reaches_minus_one: bool
    odds: int
    evens: int
    visits_minus_two_thirds: bool

    @property
    def length(self):
        return self.odds + self.evens


def signed_trace(x):
    x = Fraction(x)
    odds = evens = 0
    seen = set()
    visits = False
    while x not in seen and x <= Fraction(-1, 3):
        require(x.denominator % 2 == 1, "even denominator")
        if x == -1:
            return Trace(True, odds, evens, visits)
        if x == Fraction(-2, 3):
            visits = True
        seen.add(x)
        if x.numerator % 2:
            odds += 1
        else:
            evens += 1
        x = step(x)
    # The interval (-1/3,infinity) stays above -1/3. A repeated state
    # outside the fixed point repeats its own cycle.
    return Trace(False, odds, evens, visits)


def visitor(c, gap):
    power = 9**gap
    return Fraction(1 - 8 * c - power, 8 * power)


def normalized_residue(H, bits):
    modulus = 1 << bits
    K = pow(3, H, modulus) + 1
    return (pow(9, K, 8 * modulus) - 1) // 8


def exponent_class(c, bits):
    # Odd H give X_K=4 mod 8; even H give X_K=2 mod 8.
    # At a fixed parity, LTE gives v2(X_K(H)-X_K(H'))=2+v2(H-H').
    H = 1 if -c % 8 == 4 else 0
    require((normalized_residue(H, 3) + c) % 8 == 0, "inaccessible seed")
    for k in range(3, bits):
        if (normalized_residue(H, k + 1) + c) % (1 << (k + 1)):
            H += 1 << (k - 2)
    require((normalized_residue(H, bits) + c) % (1 << bits) == 0,
            "failed to lift the exponent residue")
    return H, 1 << (bits - 2)


@dataclass(frozen=True)
class Bracket:
    c: int
    evens: int
    upper_gap: int       # supplies 3*V-1
    lower_gap: int       # supplies V/3-1
    minimum_r: int
    first_H: int


ROWS = (
    Bracket(6787109676, 35, 9, 8, 42, 236031769657),
    Bracket(6033972566, 36, 9, 8, 45, 6005022886504),
)


def check_bracket(row):
    reference = signed_trace(-row.c)
    require(reference.reaches_minus_one and reference.evens == row.evens,
            "wrong target trace")
    traces = {}
    all_grades = {}
    d = 1
    while visitor(row.c, d) <= Fraction(-1, 3):
        tr = signed_trace(visitor(row.c, d))
        require(not tr.visits_minus_two_thirds, "possible extra-clock hit")
        traces[d] = tr
        if tr.reaches_minus_one:
            all_grades[d] = reference.evens - tr.evens - 2*d
        d += 1
    # All later signed starts increase to -1/8, inside (-1/3,infinity).
    require(0 not in all_grades.values(), "earlier balanced contact")
    require(all_grades.get(row.upper_gap) == 1 and all_grades.get(row.lower_gap) == -1,
            "the two earlier arms must bracket the target")
    require(min(row.upper_gap, row.lower_gap) >= 5, "strict cutoff needs checking")
    require(row.minimum_r == max(reference.length, traces[row.upper_gap].length,
                                 traces[row.lower_gap].length),
            "wrong common signed prefix length")
    residue, modulus = exponent_class(row.c, row.minimum_r)
    require(residue == row.first_H, "wrong H progression")
    return residue, modulus, all_grades


def affine_trace(base, stride, clock):
    base, stride = Fraction(base), Fraction(stride)
    odds = 0
    for _ in range(clock):
        require(base.denominator % 2 and stride.denominator % 2, "non-dyadic-integral input")
        require(stride.numerator % 2 == 0, "parity depends on the free integer")
        odd = base.numerator % 2
        base = step(base)
        stride *= Fraction(3 if odd else 1, 2)
        odds += odd
    return base, stride, odds


def check_parent():
    # H=1 mod 8, r=v2(X_K+12)>=5; exact r has either final phase.
    require(exponent_class(12, 5) == (1, 8), "wrong parent class")
    require(signed_trace(-12) == Trace(True, 1, 4, False), "wrong parent target")
    require(signed_trace(visitor(12, 1)) == Trace(True, 2, 1, False),
            "wrong single-sided visitor")
    # To certify X_(K-1) for H>=11, write J=2**(h-2)-1. LTE gives
    # v3(J)=H+1. The start 2**12*(J/3**12)-1 lies below q/128;
    # its twelve odd steps land at J-1 = 2*M_(h-3). The adjacent
    # Mersenne meeting gives M_(h-2) and then X_(K-1).
    require(96 * 2**12 < 3**12, "strict source cutoff failed")
    seed = visitor(12, 2)
    require(affine_trace(seed, Fraction(2**10, 9**2), 10) == (1, 1, 4),
            "wrong second earlier arm")
    # On H=25 mod 32, X_K=84 mod 128, hence r=5 and the second
    # run has length ell=v2(3*(X_K+12)/32-1)>=2.
    require(exponent_class(-84, 7) == (25, 32), "wrong second branch")
    # X_m for the earlier antecedent is covered by the reported odd D=4
    # theorem here. H=1 mod 8 gives m=2+2*3**(H-1)=4 mod 64.
    require(pow(3, 8, 32) == 1 and (9**5-41) % 256 == 128,
            "wrong depth for the smaller antecedent")
    # The zero signed prefix in the final-license problem is distinct
    # from the one with pole 41 for its smaller antecedent.
    require(affine_trace(Fraction(-4, 3), 8, 3) == (0, 3, 1), "zero prefix failed")
    require(Fraction(-7, 27) > Fraction(-1, 3), "first visitor bound failed")
    for ell in range(2, 24):
        epsilon = 2 if ell % 2 == 0 else 1
        require(affine_trace(2, 3 * 2**ell, ell)[:2] ==
                (epsilon, 3**(1 + ell//2)), "second exit failed")


def main():
    # V=4*n+3 gives 4*n+2 and 12*n+8. Replacing V by V/3 proves
    # the other phase when V=1 mod 4 and 3 divides V.
    require(affine_trace(2, 4, 2)[:2] == affine_trace(8, 12, 2)[:2] == (2, 3),
            "two-step meeting failed")
    for row in ROWS:
        residue, modulus, grades = check_bracket(row)
        print(f"c={row.c}: H={residue} mod {modulus}, r>={row.minimum_r}.")
        print(f"Earlier gaps and signed grades: {grades}")
        # Check the affine identity at and beyond its minimum precision.
        for r in (row.minimum_r, row.minimum_r + 7):
            for d, delta in ((0, 0), (row.upper_gap, 1), (row.lower_gap, -1)):
                signed = -row.c if d == 0 else visitor(row.c, d)
                base, slope, _ = affine_trace(signed, Fraction(2**r, 9**d), r)
                require(base == -1 and slope == 3**(r-row.evens+delta),
                        "incorrect lifted landing")
    check_parent()
    print("Both phases give first balanced contact at r+2. Parent formulas verified.")


if __name__ == "__main__":
    main()


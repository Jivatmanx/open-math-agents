"""Exact affine certificates for the Mersenne Z = X_m - 2 problem.

Let h=2+2*3**H, q=(2**h-1)/3, m=(h+4)/3 and A=9**(m+1), H >= 3.
Set lambda=73 for even H and 41 for odd H. Then D=v2(A-lambda)-3 >= 4.
For each row with D >= t, the target Z and the indicated B meet:

    S = c*8**(m-d)-j,   B = c*9**(m-d)-j,   T**(3*(m-d))(S) = B
    T**t(Z) = T**s(B) = (A-lambda)/2**(t+3).

The odd row and the even clock-17 row have 128*S < q. In the even
clock-9 row, S=3*2**(h-5)-5. Two eligible triplings below q prove G(S).
Alternatively one h=1 license at b=6*q-83 and the cutoff
prove it under the smaller Psi-index prior. See check_bridge_words.

Each word is checked for every positive binary lift by affine arithmetic.
The rows add certified ordinary orbits to the original X_k catalogue.
They imply G(Z) under the stated priors. The original cutoff-or-X_k
deadline and the final license at 8*q-1 are separate questions.
"""

from dataclasses import dataclass
from fractions import Fraction


def require(value, message):
    if not value:
        raise ValueError(message)


@dataclass(frozen=True)
class Row:
    pole: int
    t: int          # clock on Z, also the minimum D
    gap: int        # d in the exponent m-d
    core: int       # c
    offset: int     # j
    clock: int      # clock on B
    first_H: int    # residue of H modulo 2**(t-3)


ROWS = (
    Row(73, 9, 3, 3, 5, 12, 54),
    Row(73, 17, 5, 2, 7, 21, 5814),
    Row(41, 14, 5, 4, 5, 19, 1439),
)


def replay(slope, base, length):
    """Return the affine endpoint for input slope*k+base on all integer lifts."""
    odds = 0
    for _ in range(length):
        require(slope % 2 == 0, "parity depends on the lift")
        if base % 2:
            slope, base = 3 * slope, 3 * base + 1
            odds += 1
        slope, base = slope // 2, base // 2
    return slope, base, odds


def check_row(row):
    # r=9**(m-d), A=9**(d+1)*r. Invert the odd coefficient modulo 2**(t+3).
    stride = 1 << (row.t + 3)
    factor = 9**(row.gap + 1)
    r = (row.pole * pow(factor, -1, stride)) % stride
    require((9**row.gap * r - 17) % 8 == 0, "invalid target representative")
    z = replay(9**row.gap * stride // 8, (9**row.gap * r - 17) // 8, row.t)
    b = replay(row.core * stride, row.core * r - row.offset, row.clock)
    expected = (factor, (factor * r - row.pole) // stride)
    require(z[:2] == b[:2] == expected, "affine endpoints do not match")
    require(z[2] == 2, "wrong target odd count")

    cycle = replay(8, -row.offset, 3)
    require(cycle == (9, -row.offset, 2), "invalid three-step source identity")
    if row.t != 9:
        # S = 16*core*2**h/8**gap - offset. S < q/128 follows
        # coefficientwise, including the -1 in 3*q = 2**h - 1.
        require(6144 * row.core <= 8**row.gap and 384 * row.offset >= 1,
                "source exceeds the strict numerical cutoff")

    # The exponent m is determined modulo 2**t by H modulo 2**(t-3).
    # LTE gives these full periods for 9**(m+1) and 3**(H-1).
    period = 1 << (row.t - 3)
    require(0 <= row.first_H < period, "not a least representative")
    exp_mod = 1 << (row.t - 1)
    m = 2 + 2 * pow(3, row.first_H - 1, exp_mod)
    require(pow(9, m + 1, stride) == row.pole, "incorrect H progression")
    print(f"H = {row.first_H} mod {period}, clocks {row.t} and {row.clock}, "
          f"odd counts {z[2]} and {b[2]}; "
          f"total source clock h{4 - 3 * row.gap + row.clock:+d}.")


def check_bridge_words():
    # Even D>=9, numerical-prior proof. With w=2**(h-7), c0=(2*w-1)/3
    # is eligible because h-6 = 2 mod 6. T(c0)=w is a power of two.
    # Its triple is 2*w-1. The second eligible cofactor c1=8*w-3 is
    # below q, and its first three steps reach T(2*w-1). Here S=12*w-5.
    require(replay(8, -3, 3)[:2] == replay(2, -1, 1)[:2] == (3, -1),
            "first numerical bridge failed")
    # Put w=4*z to keep the final parities fixed.
    require(replay(96, -9, 5)[:2] == replay(48, -5, 4)[:2] == (81, -7),
            "second numerical bridge failed")

    # Alternative using earlier Psi indices. Put z=2**(h-18) and
    # b=2**(h+1)-85=6*q-83. Then b=7 mod 12 and b < 8*q-1.
    # The finite signed prefixes also give the two ordinary meetings
    # on positive lifts. M_(h-10) is below q/128 for every h >= 56.
    a = replay(2**19, -85, 19)
    require(a == replay(2**8, -1, 8) == (3**8, -1, 8), "lower h=1 bridge failed")
    high = replay(3 * 2**19, -255, 12)
    require(high == replay(3 * 2**13, -5, 6) == (3**5 * 2**7, -5, 4),
            "upper h=1 bridge failed")


def residual_arms(row):
    # At exact D, W = (A-pole)/2**(D+3) is odd. Before the row's meeting,
    # T**D Z = W, and T**(D+clock-t) B has the form (W-C)/3**j.
    den = 9**(row.gap + 1)
    off = Fraction(row.core * row.pole, den) - row.offset
    coeff = Fraction(row.core, den)
    out = []
    for i in range(row.clock + 1):
        D = i - (row.clock - row.t)
        if 4 <= D < row.t:
            slope = coeff * 2**(D + 3)
            require(slope.numerator == 1 and off.denominator == slope.denominator,
                    "residual arm does not have the stated form")
            out.append((D, -off.numerator, slope.denominator))
        if i == row.clock:
            break
        if off.numerator % 2:
            off, coeff = (3 * off + 1) / 2, (3 * coeff) / 2
        else:
            off, coeff = off / 2, coeff / 2
    require(off == 0, "end of the signed word must be zero")
    return out


def inverse_offsets(offset, power_of_two, exponent):
    """Ordinary ancestors at depth r from (3**E-C)/2**r while E stays positive."""
    states = {(offset, 0)}
    for i in range(power_of_two, 0, -1):
        extra = 1 << (i - 1)
        # An inverse halving keeps the offset and the odd count.
        next_states = set(states)
        for c, odds in states:
            if odds < exponent and (c + extra) % 3 == 0:
                next_states.add(((c + extra) // 3, odds + 1))
        states = next_states
    return states


def main():
    for row in ROWS:
        check_row(row)
    check_bridge_words()
    for row in (ROWS[0], ROWS[2]):
        triples = residual_arms(row)
        require(triples[-1] == (row.t - 1, 1, 3), "last residual relation failed")
        print(f"Pole {row.pole}: (D,C,denominator) for known (W-C)/denominator: {triples}")
    # Here E=2*m+2>=42 for H>=3; every listed inverse depth is at most 20.
    for pole, depth, offset, odd_count in ((73, 12, 5, 7), (73, 20, 10, 11),
                                            (41, 17, 10, 10)):
        require((offset, odd_count) in inverse_offsets(pole, depth, 42),
                "expected terminal ancestor missing")


if __name__ == "__main__":
    main()


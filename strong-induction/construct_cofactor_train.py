"""Build actual terminating cofactors for a fixed finite train of triplings.

The exponent bound and required low bits of the cofactor are inputs. The
construction does not change a previously specified individual cofactor.
"""

import argparse

from complete_exponent_class import NeighborPrefix, profile


def two_log_mod_three_power(unit, digits):
    exponent = 0 if unit % 3 == 1 else 1
    modulus, period = 3, 2
    for _ in range(1, digits):
        modulus *= 3
        exponent = next(e for e in (exponent, exponent+period, exponent+2*period)
                        if pow(2, e, modulus) == unit % modulus)
        period *= 3
    return exponent, period


def construct(d, residue, bits):
    if d < 1 or bits < 1 or residue % 2 != 1:
        raise ValueError("Use a positive train length and an odd cofactor residue.")
    width = max(3, bits)
    r = residue % (1 << width)
    for j in range(1, d+1):
        pair = NeighborPrefix(pow(3, j, 1 << width)*r, width)
        pair.complete()
        width = pair.bits
        modulus = 1 << width
        r = pair.residue*pow(3**j, -1, modulus) % modulus
    A, p = profile(r, width)
    for j in range(d+1):
        y, q = profile(3**j*r, width)
        assert y == A and q+j == p
    assert r % (1 << bits) == residue % (1 << bits)
    coefficient = 3**p
    n0 = (1-r)*pow(1 << width, -1, 3) % 3
    unit = A+coefficient*n0
    assert unit % 3 != 0
    e, period = two_log_mod_three_power(unit, p+1)
    while e < A.bit_length():
        e += period
    assert pow(2,e,3*coefficient) == unit % (3*coefficient)
    return r, width, A, p, e, period


def check():
    trials = 0
    for d in range(1,7):
        for r in range(1,32,2):
            construct(d, r, 5)
            trials += 1
    assert construct(1, 23, 5) == (23,5,20,3,7,54)
    r,h,A,p,e,period = construct(1, 23, 5)
    for j in range(24):
        common = 1 << (e+period*j)
        w = r+(1 << h)*((common-A)//(3**p))
        assert w % 6 == 1 and profile(w,h)[0] == profile(3*w,h)[0] == common
    print(f"Verified {trials} symbolic trains and 24 explicit terminating cofactors.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exponent", type=int, nargs="?")
    parser.add_argument("residue", type=int, nargs="?")
    parser.add_argument("bits", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use standard Python with assertions enabled.")
    if args.check:
        check()
    elif None in (args.exponent, args.residue, args.bits):
        parser.error("Pass the largest tripling exponent, an odd residue, and a bit count.")
    else:
        r,h,A,p,e,period = construct(args.exponent, args.residue, args.bits)
        print(f"Take E = {e} + {period}*n, n >= 0.")
        print(f"w = {r} + 2^{h} * ((2^E - {A}) / 3^{p}).")
        print(f"All 3^j*w with 0 <= j <= {args.exponent} reach 2^E after {h} shortcuts.")

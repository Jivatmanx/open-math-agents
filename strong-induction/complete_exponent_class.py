"""Construct a certified Collatz induction step inside an exponent progression."""

import argparse
from math import gcd


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def profile(x, steps):
    odd = 0
    for _ in range(steps):
        odd += x % 2
        x = shortcut(x)
    return x, odd


def twos(x):
    if x == 0:
        raise ValueError("The valuation at zero is not finite.")
    x = abs(x)
    return (x & -x).bit_length()-1


class NeighborPrefix:
    def __init__(self, residue, bits):
        self.bits = bits
        self.residue = residue % (1 << bits)
        profiles = [profile(self.residue + i, bits) for i in (0, 1)]
        self.ends = [end for end, _ in profiles]
        self.counts = [count for _, count in profiles]
        self.slopes = [3**count for count in self.counts]

    def choose(self, arm, parity):
        # The extra input bit changes both current endpoints by odd slopes.
        if self.ends[arm] % 2 != parity:
            self.residue += 1 << self.bits
            for i in (0, 1):
                self.ends[i] += self.slopes[i]
        for i in (0, 1):
            if self.ends[i] % 2:
                self.counts[i] += 1
                self.slopes[i] *= 3
            self.ends[i] = shortcut(self.ends[i])
        self.bits += 1

    def complete(self):
        original = self.bits
        while self.counts[0] != self.counts[1]:
            low = 0 if self.counts[0] < self.counts[1] else 1
            high = 1-low
            d = self.counts[high]-self.counts[low]
            offset = self.ends[high] - 3**d*self.ends[low]
            m = twos(3**d-1)
            if offset % (1 << (m+1)) == 0:
                self.choose(low, 1)
                halvings = m-1
            else:
                halvings = twos(offset)
            for _ in range(halvings):
                self.choose(low, 0)
            self.choose(low, 1)
            assert self.counts[high]-self.counts[low] == d-1

        while self.ends[0] != self.ends[1]:
            low = 0 if self.ends[0] < self.ends[1] else 1
            gap = self.ends[1-low]-self.ends[low]
            self.choose(low, 0)
            if gap % 2:
                v = twos(3*gap+1)
                for _ in range(v-1):
                    self.choose(low, 0)
                self.choose(low, 1)
            assert self.counts[0] == self.counts[1]
            assert 0 <= self.ends[1-low]-self.ends[low] < gap
        assert self.bits <= 13*original+13
        assert profile(self.residue, self.bits) == profile(self.residue+1, self.bits)


def exponent_residue(r, t):
    """Invert 3**k in its binary unit subgroup by adding one exponent bit at a time."""
    if t < 3 or r % 8 not in (1, 3):
        raise ValueError("The residue must be a power of three modulo 8.")
    k = 0 if r % 8 == 1 else 1
    for j in range(3, t):
        mod = 1 << (j+1)
        if pow(3, k, mod) != r % mod:
            k += 1 << (j-2)
    assert pow(3, k, 1 << t) == r % (1 << t)
    return k


def refine(a, modulus):
    if modulus <= 0:
        raise ValueError("Use a positive modulus.")
    h = max(3, twos(modulus)+2)
    pair = NeighborPrefix(pow(3, a % modulus, 1 << h), h)
    pair.complete()
    period = 1 << (pair.bits-2)
    e = exponent_residue(pair.residue, pair.bits)
    odd = modulus // gcd(modulus, period)
    if odd > 1:
        e += period*((a-e)*pow(period, -1, odd) % odd)
    assert e % modulus == a % modulus
    return e, period*odd, pair


# k modulo P; after t shortcuts, both r and r+1 have endpoint c and weight p.
EXAMPLES = [
    (240, 256, 10, 193, 47, 5),
    (121, 128, 9, 291, 47, 4),
    (626, 2048, 13, 4297, 128, 5),
    (443, 512, 11, 315, 38, 5),
    (20, 64, 8, 145, 47, 4),
    (469, 512, 11, 947, 38, 4),
    (198, 256, 10, 473, 38, 4),
    (151, 256, 10, 587, 47, 4),
]


def check():
    for k, period, t, r, end, p in EXAMPLES:
        assert period == 1 << (t-2) and exponent_residue(r, t) == k
        assert profile(r, t) == profile(r+1, t) == (end, p)
    for h in range(3, 13):
        for r in range(1 << h):
            pair = NeighborPrefix(r, h)
            pair.complete()
            assert pair.residue % (1 << h) == r
    for m in range(2, 26):
        h = 3*m
        pair = NeighborPrefix((1 << h)-5, h+1)
        pair.complete()
        k = exponent_residue(pair.residue, pair.bits)
        assert k % 4 == 3 and (pow(3, k, 1 << (h+1))+5) % (1 << (h+1)) == 1 << h
        assert pair.bits >= 4*m-2
    for modulus in range(1, 97):
        for a in range(modulus):
            k, period, pair = refine(a, modulus)
            assert period % modulus == 0 and k % modulus == a
            assert pow(3, k, 1 << pair.bits) == pair.residue
            assert pow(3, k+period, 1 << pair.bits) == pair.residue
    print("Verified eight explicit classes, every binary prefix of length 3 through 12,")
    print("24 exact valuation shells, and every exponent progression of modulus at most 96.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("residue", type=int, nargs="?")
    parser.add_argument("modulus", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use standard Python with assertions enabled.")
    if args.check:
        check()
    elif args.residue is None or args.modulus is None or args.modulus <= 0:
        parser.error("Pass a residue and positive modulus, or --check.")
    else:
        k, period, pair = refine(args.residue, args.modulus)
        print(f"k = {k} modulo {period} (positive exponents)")
        print(f"3^k = {pair.residue} modulo 2^{pair.bits}")
        print(f"Common shortcut clock {pair.bits}, representative endpoint {pair.ends[0]}, "
              f"odd departures on each side {pair.counts[0]}")

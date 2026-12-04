"""Exact finite exponent induction and independent checks of the local formulas."""

import argparse
import time


def step(n):
    return (3*n + 1)//2 if n % 2 else n//2


def profile(n, clock):
    odds = 0
    for _ in range(clock):
        odds += n % 2
        n = step(n)
    return n, odds


class BlockMap:
    def __init__(self, bits):
        self.bits = bits
        self.mask = (1 << bits) - 1
        rows = [profile(r, bits) for r in range(1 << bits)]
        self.ends = [end for end, _ in rows]
        self.odds = [p for _, p in rows]
        self.slopes = [3**p for p in self.odds]

    def finish(self, n, clock):
        """Return the endpoint and odd count at a multiple of the block length."""
        assert clock % self.bits == 0
        count = 0
        for _ in range(clock//self.bits):
            r = n & self.mask
            n = (n >> self.bits)*self.slopes[r] + self.ends[r]
            count += self.odds[r]
        return n, count

    def reach_root(self, n):
        """Return a clock witnessing arrival at 1 or 2, which both reach 1."""
        mask, bits = self.mask, self.bits
        slopes, ends = self.slopes, self.ends
        blocks = 0
        while n > 2:
            r = n & mask
            n = (n >> bits)*slopes[r] + ends[r]
            blocks += 1
        assert n in (1, 2)
        return blocks*bits


def finite_induction(limit, horizon):
    blocks = BlockMap(16)
    assert horizon % blocks.bits == 0
    mask = (1 << horizon) - 1
    coefficients = [3**p for p in range(horizon+1)]
    earlier = {}
    power = residue = 1
    by_meeting = by_root = largest_clock = largest_exponent = 0
    for k in range(limit+1):
        end, p = blocks.finish(residue, horizon)
        offset = (end << horizon) - coefficients[p]*residue
        # The numerator for the true input is 3**(k+p) + offset.
        key = (k+p, offset)
        if key in earlier:
            assert earlier[key] < k
            by_meeting += 1
        elif k:
            clock = blocks.reach_root(power)
            by_root += 1
            if clock > largest_clock:
                largest_clock, largest_exponent = clock, k
        else:
            assert power == 1
        earlier[key] = k
        power *= 3
        residue = 3*residue & mask
    assert by_meeting + by_root == limit
    return by_meeting, by_root, largest_clock, largest_exponent


def check_periods():
    for t in range(4, 15):
        M = 1 << t
        period = M//4
        failures = 0
        in_cycle = set()
        for k in range(period, 2*period):
            y = pow(3, k, M)
            in_cycle.add(y)
            yy, p = profile(y, t)
            yp, q = profile(y+1, t)
            failures += (yy, p) != (yp, q)
            if y == M-5 and 2*t <= k:
                high = 3**k
                high_path = {high}
                for _ in range(t):
                    high = step(high)
                    high_path.add(high)
                # A gap larger than t cannot meet by the elementary size bound.
                for j in range(k-t, k):
                    low = 3**j
                    for _ in range(t+1):
                        assert low not in high_path
                        low = step(low)
        assert len(in_cycle) == period
        assert all(r % 8 in (1, 3) for r in in_cycle)
        if t in (7, 10, 14):
            print(f"Clock {t}: {period-failures}/{period} adjacent exponent steps meet")
    assert profile(59, 7) == (38, 4) and profile(177, 7) == (38, 3)

def first_arrival(k):
    n = 3**k
    shortcuts = odd_steps = 0
    while n > 1:
        even = 3*n + 1
        twos = (even & -even).bit_length() - 1
        n = even >> twos
        shortcuts += twos
        odd_steps += 1
    assert n == 1
    return shortcuts, shortcuts + odd_steps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=65536)
    parser.add_argument("--horizon", type=int, default=4096)
    args = parser.parse_args()
    if args.limit < 0 or args.horizon < 16 or args.horizon % 16:
        parser.error("Use a nonnegative exponent limit and a positive multiple of 16 for the horizon.")
    start = time.monotonic()
    check_periods()
    via_lower, via_root, top, exponent = finite_induction(args.limit, args.horizon)
    print(f"Verified all exponents 0 through {args.limit}.")
    print(f"Positive exponents proved by an earlier power: {via_lower}; by hitting 1 or 2: {via_root}.")
    print(f"Longest explicit fallback witness: {top} shortcuts, at exponent {exponent}.")
    for k in sorted({exponent, args.limit}):
        shortcuts, ordinary = first_arrival(k)
        print(f"Independent first arrival for exponent {k}: {shortcuts} shortcuts, {ordinary} ordinary steps.")
    print(f"Elapsed: {time.monotonic()-start:.1f} s.")

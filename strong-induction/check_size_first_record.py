"""Bound all mixtures of odd and even departures into the 127299 Mersenne suffix.

At the first reverse crossing of 3^k/2^r > 2^L, the shift of x+1 is less
than half the number of evens, and every nonempty forward prefix from the
crossing state has gain greater than one. This gives short binary intervals.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from hashlib import sha256
from pathlib import Path
import json

from rise_ternary_exact import Integer, reciprocal

H = 610809
J = H+1
SUFFIX_CLOCK = 1096154
ODD_BUDGET = 250500


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def step(x):
    if x & 1:
        return (3*x+1)//2
    return x//2


def core_value():
    return (3**1273 << 126026)-1


def core_profile():
    """Replay both the initial 1273 shortcuts and the suffix using 8-bit blocks."""
    source = (1 << 127299)-1
    for _ in range(1273):
        require(source & 1, "initial departure is even")
        source = step(source)
    require(source == core_value(), "incorrect core")
    blocks = []
    for low in range(256):
        x, odds = low, 0
        for _ in range(8):
            odds += x & 1
            x = step(x)
        blocks.append((x, 3**odds, odds))
    x, count = Integer(source), 0
    for _ in range(SUFFIX_CLOCK//8):
        land, factor, odds = blocks[int(x & 255)]
        x = (x >> 8)*factor+land
        count += odds
    for _ in range(SUFFIX_CLOCK % 8):
        count += int(x & 1)
        x = step(x)
    require((x, count) == (5, 610811), "incorrect forward suffix")
    return SUFFIX_CLOCK, count


def budget():
    power = 3**(J+ODD_BUDGET)
    cap = power.bit_length()-1-(SUFFIX_CLOCK+ODD_BUDGET-1)
    # At the first excluded even count the strict integer gap dominates
    # the additive term in the affine inequality. U exceeds 2^(cap+1)*3^K/4.
    require(1 << (SUFFIX_CLOCK+ODD_BUDGET+cap) > power, "even cap")
    require(2*3**H > 2*(J+ODD_BUDGET)+cap+4, "insufficient size of U")
    lo, hi = 0, ODD_BUDGET
    while lo < hi:
        mid = (lo+hi)//2
        if 1 << (SUFFIX_CLOCK+mid-1) < 3**(J+mid):
            hi = mid
        else:
            lo = mid+1
    return lo, cap


def good_residues(bits):
    """Lift exactly the low bits whose every forward prefix has gain >1."""
    active = [(0, 0, 0, 1)]
    for j in range(bits):
        next_active = []
        size = 1 << j
        for x, landing, odds, factor in active:
            for digit in (0, 1):
                value = landing+digit*factor
                odd = value & 1
                new_factor = factor*(3 if odd else 1)
                if new_factor > 2*size:
                    next_active.append((x+digit*size, step(value), odds+odd, new_factor))
        active = next_active
    active.sort()
    return active, [row[0] for row in active]


def record_sieve(level=1024, look=1024, first=17, cap=18491, verbose=False):
    require(0 < first <= look <= level, "invalid prefix length")
    require((1 << (SUFFIX_CLOCK-3)) > (Integer(3)**J)*(1 << level), "gain threshold")
    rows = []
    odds, power = 0, Integer(1)
    for evens in range(cap+1):
        while power.bit_length() <= level+odds+evens:
            odds += 1
            power *= 3
        require(odds <= ODD_BUDGET, "unexpected record count")
        rows.append((odds, odds+evens))
    precision = rows[-1][0]
    require(precision <= J, "invalid logarithm precision")
    modulus = Integer(3)**precision
    u = pow(reciprocal(precision), -1, modulus)
    shifted = (Integer(core_value()+1)+pow(Integer(2), SUFFIX_CLOCK+1, modulus)*u) % modulus
    minimum = [0]
    odds = 0
    for clk in range(1, look+1):
        while 3**odds <= 1 << clk:
            odds += 1
        minimum.append(odds)
    live, keys = good_residues(first)
    binary_modulus = 1 << look
    mask, block_mask = binary_modulus-1, (1 << first)-1
    inv_three = pow(3, -1, binary_modulus)
    power, inverse = Integer(1), 1
    previous_odds = previous_clock = 0
    histogram = [0]*(look+1)
    total = past_lookup = longest = 0
    hardest = None
    survivors = []

    for evens, (odds, clocks) in enumerate(rows):
        delta = odds-previous_odds
        power *= Integer(3)**delta
        shifted = (shifted << (clocks-previous_clock)) % modulus
        inverse = inverse*pow(inv_three, delta, binary_modulus) & mask
        previous_clock, previous_odds = clocks, odds
        # 2^r*(X+1) is zero mod 2^look. Divide after removing the ternary remainder.
        remainder = int(shifted % power)
        floor_low = -remainder*inverse & mask
        top = floor_low-1
        bottom = top-evens//2
        total += top-bottom+1
        for block in range(bottom >> first, (top >> first)+1):
            base = block << first
            low = max(0, bottom-base)
            high = min(block_mask, top-base)
            left, right = bisect_left(keys, low), bisect_right(keys, high)
            past_lookup += right-left
            for residue, landing, count, factor in live[left:right]:
                start = base+residue
                value = landing+factor*((start & mask) >> first)
                clk = first
                while clk < look:
                    count += value & 1
                    value = step(value)
                    clk += 1
                    if count < minimum[clk]:
                        break
                else:
                    survivors.append([evens, odds, top-start])
                histogram[clk] += 1
                if clk > longest:
                    longest = clk
                    hardest = [evens, odds, top-start]
        if verbose and evens and evens % 2048 == 0:
            print("reverse evens", evens, "starts", total, "longest", longest, flush=True)
    return {
        "H": H, "suffix_clock": SUFFIX_CLOCK, "budget": ODD_BUDGET, "max_evens": cap,
        "record_power": level, "forward_prefix_cap": look, "lookup_bits": first,
        "count_pairs": len(rows), "smallest_record_odds": rows[0][0], "largest_record_odds": precision,
        "interval_starts": total, "past_lookup": past_lookup, "largest_prefix_examined": longest,
        "first_longest_row": hardest, "survivors": survivors,
        "histogram_sha256": sha256(json.dumps(histogram, separators=(",", ":")).encode()).hexdigest()
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path)
    parser.add_argument("--bits", type=int, default=17)
    parser.add_argument("--record", type=int, default=1024)
    parser.add_argument("--look", type=int, default=1024)
    args = parser.parse_args()
    print("core", core_profile(), "budget", budget(), flush=True)
    require(budget() == (218890, 18491), "budget did not reproduce")
    result = record_sieve(args.record, args.look, args.bits, verbose=True)
    if (args.record, args.look) == (1024, 1024):
        require(result["survivors"] == [] and result["largest_prefix_examined"] == 352,
                "gain exclusion did not reproduce")
    if args.out:
        args.out.write_bytes((json.dumps(result, indent=2)+"\n").encode())
    print(result, flush=True)

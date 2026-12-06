"""Exact maximum reverse gain at the benchmark, allowing every word.

This version uses the unshifted coordinate, direct modular exponentiation
for the actual U, and direct integer division for each candidate interval.
Run with Python 3. The optional python-flint package speeds up large powers.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
import json
from pathlib import Path

try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def target_residue(precision):
    # U_i=(4^(3^i)-1)/3^(i+1). Cubing gives U_(i+1)=U_i mod 3^(i+1).
    check(1 <= precision <= 610810, "invalid target precision")
    modulus = Integer(3)**precision
    u = (pow(Integer(4), modulus//3, modulus*modulus)-1)//modulus
    core = (Integer(3)**1273 << 126026)-1
    return (core+pow(Integer(2), 1096155, modulus)*u) % modulus


def count_pairs(even_cap, numerator, denominator):
    """Enumerate Q < 3^k/2^r <= 3Q/2, with Q=numerator/denominator."""
    power = Integer(1)
    pairs = []
    # (3/2)^2 > 2 gives this coarse, integer upper bound on a first crossing.
    for odds in range(1, 2*(even_cap+numerator.bit_length()+2)+1):
        power *= 3
        clocks = ((power*denominator-1)//numerator).bit_length()-1
        evens = clocks-odds
        if 0 <= evens <= even_cap and 2*power*denominator <= (3*numerator << clocks):
            pairs.append((odds, evens, clocks))
    check([e for _, e, _ in pairs] == list(range(even_cap+1)), "missing count pair")
    return pairs


def replay(value, clocks):
    odds = 0
    letters = []
    for _ in range(clocks):
        if value & 1:
            value = (3*value+1)//2
            odds += 1
            letters.append("O")
        else:
            value //= 2
            letters.append("E")
    return value, odds, "".join(letters)


def first_block(bits):
    table = []
    for start in range(1 << bits):
        value, odds, power = start, 0, 1
        for clk in range(1, bits+1):
            if value & 1:
                odds += 1
                power *= 3
                value = 3*value+1
            value //= 2
            if power <= 1 << clk:
                break
        else:
            table.append((start, value, odds, power))
    return table, [row[0] for row in table]


def exact_match(target, odd_power, odds, clocks, offset):
    reduced_target = int(target % odd_power)
    start = (reduced_target << clocks)//int(odd_power)-offset
    if start < 0:
        start += 1 << clocks
        reduced_target += int(odd_power)
    landing, count, letters = replay(start, clocks)
    if (landing, count) == (reduced_target, odds):
        return letters
    return None


def gain_requirements(clocks):
    result = [0]
    odds = 0
    for time in range(1, clocks+1):
        while 3**odds <= 1 << time:
            odds += 1
        result.append(odds)
    return result


def screen(value, odds, clk, stop, short_blocks, minimum):
    """Sampling every eighth clock is a conservative rejection test."""
    while clk+8 <= stop:
        low, block_odds, slope = short_blocks[value & 255]
        value = low+slope*(value >> 8)
        odds += block_odds
        clk += 8
        if odds < minimum[clk]:
            return False, clk
    while clk < stop:
        if value & 1:
            value = 3*value+1
            odds += 1
        value //= 2
        clk += 1
        if odds < minimum[clk]:
            return False, clk
    return True, clk


def scan(even_cap=18491, numerator=81, denominator=64, look=512, bits=16, verbose=False):
    check(numerator >= denominator > 0 and look >= bits > 0, "invalid parameters")
    pairs = count_pairs(even_cap, numerator, denominator)
    precision = pairs[-1][0]
    target = target_residue(precision)
    table, keys = first_block(bits)
    short_blocks = []
    for start in range(256):
        landing, count, _ = replay(start, 8)
        short_blocks.append((landing, count, 3**count))
    minimum = gain_requirements(look)
    odd_power, previous = Integer(1), 0
    total = kept = rechecks = longest = 0
    hits = []
    for odds, evens, clocks in pairs:
        odd_power *= Integer(3)**(odds-previous)
        previous = odds
        stop = min(look, clocks)
        mask = (1 << stop)-1
        top = int((((target % odd_power) << clocks)//odd_power) & mask)
        bottom = top-odds//3
        total += top-bottom+1

        if clocks < bits:
            for offset in range(odds//3+1):
                rechecks += 1
                match = exact_match(target, odd_power, odds, clocks, offset)
                if match is not None:
                    hits.append([evens, odds, offset, match])
            continue

        for block in range(bottom >> bits, (top >> bits)+1):
            base = block << bits
            lo, hi = bisect_left(keys, bottom-base), bisect_right(keys, top-base)
            kept += hi-lo
            for low_start, landing, prefix_odds, slope in table[lo:hi]:
                binary_residue = (base+low_start) & mask
                at_block = landing+slope*(binary_residue >> bits)
                live, examined = screen(at_block, prefix_odds, bits, stop, short_blocks, minimum)
                longest = max(longest, examined)
                if live:
                    rechecks += 1
                    offset = top-base-low_start
                    match = exact_match(target, odd_power, odds, clocks, offset)
                    if match is not None:
                        hits.append([evens, odds, offset, match])
        if verbose and evens and evens % 2048 == 0:
            print("even count", evens, "starts", total, "matches", len(hits), flush=True)
    return {
        "H": 610809, "gain_numerator": numerator, "gain_denominator": denominator,
        "even_cap": even_cap, "count_pairs": len(pairs), "largest_record_odds": precision,
        "interval_starts": total, "surviving_lookup": kept, "exact_replays": rechecks,
        "largest_prefix_screen": longest, "crossings": hits, "forward_prefix_cap": look,
        "lookup_bits": bits
    }


def check_attainment():
    check(target_residue(4) == 10, "incorrect residue modulo 81")
    check(replay(7, 6) == (10, 4, "OOOEOE"), "incorrect attaining word")
    # Thus T^6(7+64j)=10+81j for every nonnegative j.


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path)
    parser.add_argument("--numerator", type=int, default=81)
    parser.add_argument("--denominator", type=int, default=64)
    parser.add_argument("--evens", type=int, default=18491)
    parser.add_argument("--look", type=int, default=512)
    args = parser.parse_args()
    check_attainment()
    result = scan(args.evens, args.numerator, args.denominator, args.look, verbose=True)
    if (args.evens, args.numerator, args.denominator) == (18491, 81, 64):
        check(result["crossings"] == [] and result["interval_starts"] == 97442778,
              "maximum gain did not reproduce")
    if args.out:
        args.out.write_bytes((json.dumps(result, indent=2)+"\n").encode())
    print(result, flush=True)

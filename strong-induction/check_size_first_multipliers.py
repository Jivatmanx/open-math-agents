"""Construct and verify licensed multiplier cylinders for the specified suffix.

All ternary arithmetic has explicit finite precision. The logarithm and
exponential tests also work beyond H+1 trits, where the linear approximation
to the multiplier map can fail. Pure Python suffices. python-flint is optional.
"""
from hashlib import sha256
from math import factorial
from pathlib import Path
import json

from rise_ternary_exact import Integer, reciprocal
from check_size_first_record import core_value, require

J = 610810
CLOCK = 1096154


def ternary_order(value):
    """Return the finite valuation. Use binary search for known large orders."""
    if value == 0:
        raise ValueError("zero has infinite valuation")
    value = abs(value)
    lo, hi = 0, 1
    while value % (Integer(3)**hi) == 0:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if value % (Integer(3)**mid) == 0:
            lo = mid
        else:
            hi = mid
    return lo


def local_series(x, precision, log_series):
    """Compute log(1+3^J*x)/3^J or (exp(3^J*x)-1)/3^J modulo 3^P."""
    modulus = Integer(3)**precision
    residue = Integer(0)
    # Both v3(j) and v3(j!) are <= j-1. This bounds the entire omitted tail.
    last = (precision-1)//(J-1)+1
    for j in range(1, last+1):
        divisor = j if log_series else factorial(j)
        order = ternary_order(divisor)
        power = J*(j-1)-order
        if power >= precision:
            continue
        scale = Integer(3)**power
        remaining = modulus//scale
        unit = divisor//(3**order)
        coeff = pow(Integer(unit), -1, remaining)
        if log_series and j % 2 == 0:
            coeff = -coeff
        residue += scale*((coeff*pow(x, j, remaining)) % remaining)
    return residue % modulus


def construct(initial, depth, tail_odds):
    precision = depth+tail_odds+2
    modulus = Integer(3)**precision
    index_unit = reciprocal(precision)
    log_unit = pow(index_unit, -1, modulus)
    small_modulus = Integer(3)**(depth+1)
    initial_u = local_series(initial*log_unit, depth+1, False)
    core, clock = core_value(), CLOCK
    start = (core+pow(Integer(2), clock+1, small_modulus)*initial_u) % small_modulus
    switched = start % 3 == 0
    if switched:
        # T^3(4c+1)=T(c), with one odd on each of the corresponding arms.
        core, clock = 4*core+1, clock+2
        start = (4*start+1) % small_modulus
    require(start % 3 != 0, "no ternary unit in the pair")
    bias, denominator, elapsed = 0, 1, 0
    moves = bytearray()
    for _ in range(depth):
        j = next(j for j in (1,2,3,4) if ((start << j) % 9) in (4,7))
        start = ((start << j)-1)//3
        bias = (bias << j)+denominator
        denominator *= 3
        elapsed += j
        moves.append(j)
    require(denominator == 3**depth, "wrong denominator")
    # This uniform integer inequality suffices for every positive member of
    # the resulting progression, including its least positive representative.
    size_coeff = ((Integer(core)+(Integer(1) << (clock+1))) << elapsed)+denominator
    require((size_coeff << (tail_odds+7)) < 4*Integer(3)**(J+depth+tail_odds),
            "tail does not give the cutoff license")

    chosen_unit = 4*pow(2, -tail_odds, 9) % 9
    tail_power = Integer(3)**tail_odds
    target = tail_power*chosen_unit-1
    rhs = (denominator*target+bias-(Integer(core) << elapsed)) % modulus
    chosen_u = (rhs*pow(Integer(2), -elapsed-clock-1, modulus)) % modulus
    # log(1+3^J*U_m)=m*3^J*log(4)/3.
    multiplier = (local_series(chosen_u, precision, True)*index_unit) % modulus
    require((multiplier-initial) % denominator == 0, "missed original cylinder")
    actual_u = local_series(multiplier*log_unit, precision, False)
    require(actual_u == chosen_u, "failed nonlinear inverse check")

    # Check every inverse edge a second time at the chosen multiplier.
    state = (Integer(core)+pow(Integer(2), clock+1, modulus)*actual_u) % modulus
    for j in moves:
        state, rem = divmod((state << j)-1, 3)
        require(rem == 0 and state % 6 in (1,5), "invalid odd-unit inverse")
    unit, rem = divmod(state+1, tail_power)
    require(rem == 0 and (unit*pow(2, tail_odds, 9)) % 9 == 4,
            "final tail failed the cofactor license")
    m = int(multiplier)
    raw = m.to_bytes((m.bit_length()+7)//8, "big")
    return {
        "initial": initial, "depth": depth, "core_switched": bool(switched),
        "ordinary_inverse_odds": depth, "ordinary_inverse_steps": elapsed,
        "final_reverse_odds": tail_odds, "precision": precision,
        "agreement_with_initial": ternary_order(multiplier-initial) if multiplier != initial else None,
        "least_residue_bits": m.bit_length(), "residue_bytes_sha256": sha256(raw).hexdigest(),
        "positive_members_have_128b_below_q": True
    }


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    examples = [construct(1, 1024, 224000), construct(2, 6, 224000),
                construct(2, 8, J+40)]
    first = examples[0]
    require(first["residue_bytes_sha256"] == "a17e6c17afd314112fe6bb3fbbf2595c18ac486d424fc30ce63030cda12c1c19",
            "neighboring class differs from the supplied checker")
    require(first["ordinary_inverse_steps"] == 2375 and first["agreement_with_initial"] < 31612,
            "incorrect neighbor")
    require(examples[1]["core_switched"] and examples[2]["core_switched"],
            "missing switched-core control")
    print(json.dumps(examples, indent=2), flush=True)
    if args.out:
        args.out.write_bytes((json.dumps(examples, indent=2)+"\n").encode())

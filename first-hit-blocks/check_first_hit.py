"""Construct a five-term Collatz block for a given target and ordinary clock.

Run with two positive integers, TARGET CLOCK, or run without arguments for the
exact finite replay. All calculations use standard Python integer arithmetic.
"""

import sys


def ordinary(x):
    return 3 * x + 1 if x % 2 else x // 2


def shortcut_trace(x, t):
    odd = 0
    for _ in range(t):
        if x % 2:
            odd += 1
            x = (3 * x + 1) // 2
        else:
            x //= 2
    return x, odd


def first_hit_check(n, target, clock, expected_odds):
    x = n
    odds = 0
    for _ in range(clock):
        assert x > target
        odds += x % 2
        x = ordinary(x)
    assert x == target and odds == expected_odds


LOG_81 = {pow(2, a, 81): a for a in range(54)}


def five(target, clock, *, use_minimum=True):
    if target < 1 or target % 3 == 0 or clock < 68:
        raise ValueError("Use a positive target coprime to 3 and an ordinary clock of at least 68.")
    if use_minimum and pow(2, clock - 11, 27) * target % 27 == 11:
        z = ((target << (clock - 11)) - 11) // 27
        return 98 + 256 * z, 3
    exponent = clock - 12
    short = LOG_81[(pow(2, exponent, 81) * target - 33) % 81]
    dividend = (target << exponent) - (1 << short) - 33
    z, remainder = divmod(dividend, 81)
    assert remainder == 0 and z > target
    return 98 + 256 * z, 4


def audit():
    assert set(LOG_81) == {n for n in range(81) if n % 3}
    assert all(shortcut_trace(98 + i, 8) == (11, 3) for i in range(5))
    survivors = [
        r for r in range(512)
        if all(shortcut_trace(r + i, 9)[1] <= 3 for i in range(5))
    ]
    assert survivors == [354]
    blocks = 0
    for target in [n for n in range(1, 82) if n % 3] + [2**50 + 1, 2**64 + 3]:
        for clock in range(68, 68 + 54):
            for minimum in (True, False):
                start, odds = five(target, clock, use_minimum=minimum)
                for i in range(5):
                    first_hit_check(start + i, target, clock, odds)
                blocks += 1
    assert all((pow(2, h - 11, 27) == 11) == (h % 18 == 6) for h in range(68, 250))
    print(f"All 512 binary residues checked. The sole survivor was {survivors[0]}.")
    print(f"Checked {blocks} constructed blocks ({5*blocks} ordinary first-arrival paths).")
    for clock in (68, 78):
        start, odds = five(1, clock)
        print(f"Target 1, clock {clock}, odd steps {odds}, starts {start} through {start+4}.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3:
        b, h = map(int, sys.argv[1:])
        x, q = five(b, h)
        for i in range(5):
            first_hit_check(x + i, b, h, q)
        print(f"Starts {x} through {x+4} first reach {b} at step {h}, with {q} odd steps each.")
    else:
        raise SystemExit("Usage: python check_first_hit.py [TARGET CLOCK]")

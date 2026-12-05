"""Decide all balanced equal-clock meetings for a prescribed Collatz exponent.

Run: python check_normalized_scores.py 3
     python check_normalized_scores.py --self-test

The earlier catalogue is followed to its first hits, justified by the smaller
tripling prior. The target is followed only to a proved finite deadline.
"""

import argparse
from dataclasses import dataclass
import json


def step(x):
    return (3*x + 1)//2 if x & 1 else x//2


def native(j):
    return (9**j - 1)//8


@dataclass(frozen=True)
class Hit:
    clock: int
    odds: int


def first_scalar(x):
    clock = odds = 0
    while x != 1:
        odds += x & 1
        x = step(x)
        clock += 1
    return Hit(clock, odds)


class EarlierPaths:
    """Skip a fixed parity block only when a first hit inside it is impossible."""

    def __init__(self, width=12):
        self.width = width
        self.size = 1 << width
        self.mask = self.size - 1
        self.rows = []
        self.tails = {1: Hit(0, 0)}
        for residue in range(self.size):
            x, odds = residue, 0
            for _ in range(width):
                odds += x & 1
                x = step(x)
            self.rows.append((3**odds, x, odds))

    def first(self, x):
        clock = odds = 0
        while x >= self.size:
            # T(y) >= y/2, so clocks strictly below width cannot hit 1.
            slope, tail, count = self.rows[x & self.mask]
            x = slope * (x >> self.width) + tail
            clock += self.width
            odds += count
        if x not in self.tails:
            self.tails[x] = first_scalar(x)
        tail = self.tails[x]
        return Hit(clock + tail.clock, odds + tail.odds)


def score(j, hit):
    return 4*j + 2*hit.odds - hit.clock


def scan_target(k, x, cap):
    L = (x - 1).bit_length()
    delta = max(0, cap - 4*k + L)
    sharp = L + 7*delta
    proposed = L + 8*(1 + delta)
    p = 0
    for t in range(sharp + 1):
        if x == 1:
            return "hit", t, p, x, L, proposed, sharp
        if 4*k + 2*p - t - cap >= x.bit_length():
            return "crossing", t, p, x, L, proposed, sharp
        if t < sharp:
            p += x & 1
            x = step(x)
    raise AssertionError("proved deadline violated")


def compact(x):
    # Hex remains exact when decimal conversion exceeds Python's digit limit.
    return x if x.bit_length() <= 160 else hex(x)


def decide(h, engine=None):
    if h < 0:
        raise ValueError("H must be a nonnegative integer")
    engine = engine or EarlierPaths()
    k = 3**h + 1
    scores = {}
    x = 1
    for j in range(1, k):
        hit = engine.first(x)
        scores.setdefault(score(j, hit), []).append((j, hit.clock))
        x = 9*x + 1
    cap = max(scores)
    outcome, t, p, y, L, B, sharp = scan_target(k, x, cap)
    result = dict(H=h, K=k, L=L, earlier_max=cap, proposed_deadline=B,
                  sharp_deadline=sharp, stop=outcome, clock=t, prefix_odds=p)
    if outcome == "crossing":
        q = (4**k - 1)//3
        a, b, certified = residue_visitor(y, q)
        result.update(balanced=False, state=compact(y), floor_log2_state=y.bit_length()-1,
                      excess=4*k + 2*p - t - cap,
                      ordinary_visitor=dict(clock=a, b=compact(b), proper=b < q,
                                            certified_by_cutoff=certified))
    else:
        value = 4*k + 2*p - t
        matches = scores.get(value, [])
        result.update(balanced=bool(matches), terminal_score=value,
                      matching_indices=[j for j, _ in matches])
        if matches:
            j, first = matches[-1]
            result.update(root_witness=dict(j=j, common_state=1, clock=max(t, first)))
    return result


def actual_prefix(x, clock):
    p = 0
    for _ in range(clock):
        p += x & 1
        x = step(x)
    return x, p


def residue_visitor(y, q):
    """Return the unique one-odd-then-halvings candidate and its cutoff test."""
    if y <= 0 or y % 3 == 0:
        raise ValueError("the normalized visitor test requires a positive unit modulo 3")
    a = next(a for a in range(1, 19) if (y << a) % 27 == 10)
    b = ((y << a) - 1)//9
    assert 9*b + 1 == (y << a) and b % 6 == 1
    return a, b, 128*b < q


def block_witness(y, q):
    """Single positive odd run on the triple. Certify its core by the cutoff."""
    w = y + 1
    m = 0
    while w % 3 == 0:
        w //= 3
        m += 1
    charge = (1 << m) * w
    if m == 0 or charge % 9 != 4 or charge >= 3*q + 1 or 128*w >= q:
        return None
    b = (charge - 1)//3
    assert b % 6 == 1 and b < q
    assert actual_prefix(b, m)[0] == w and actual_prefix(3*b, m)[0] == y
    return b, m, w


def check_record_crossings(engine):
    # Test every eligible normalized index in this wider range. Most of these
    # indices are outside the special sequence 3**H+1.
    records = certified = inside = 0
    top = -1
    x = 1
    for k in range(1, 4097):
        value = score(k, engine.first(x))
        if k > 1 and k % 3 == 1 and value > top:
            q = (4**k - 1)//3
            outcome, clock, p, y, *_ = scan_target(k, x, top)
            assert outcome == "crossing" and 4*k + 2*p - clock - top >= y.bit_length()
            a, b, ok = residue_visitor(y, q)
            assert actual_prefix(3*b, a)[0] == y
            records += 1
            certified += int(ok)
            inside += int(128*y < q)
        top = max(top, value)
        x = 9*x + 1
    assert (records, certified, inside) == (22, 22, 22)
    print("2 <= K <= 4096, K = 1 mod 3: all 22 new global score records had both "
          "the first crossing state and its residue visitor cofactor below the direct cutoff.")


def self_test():
    engines = EarlierPaths()
    boundary = decide(0, engines)
    assert boundary["stop"] == "crossing" and boundary["clock"] == 0
    assert step(native(2)) == step(3) == 5
    for j in range(1, 201):
        assert engines.first(native(j)) == first_scalar(native(j))
    for h, expected in ((2, (10, 36, 29, 237, 204, 28, False)),
                        (3, (28, 131, 86, 934, 821, 90, True))):
        result = decide(h, engines)
        values = tuple(result[k] for k in ("K", "earlier_max", "L", "proposed_deadline",
                                            "sharp_deadline", "terminal_score", "balanced"))
        assert values == expected, (values, expected)
        print(json.dumps(result))
    assert [score(j, engines.first(native(j))) for j in range(1, 10)] == [4,5,19,9,11,26,26,21,36]
    assert score(27, engines.first(native(27))) == 131
    assert actual_prefix(native(28), 29) == (799466813982583695245, 8)
    assert actual_prefix(native(25), 29) == (799466813982583695245, 14)
    y, _ = actual_prefix(native(10), 59)
    assert y == 1922 and block_witness(y, (4**10-1)//3) == (427, 1, 641)
    q10 = (4**10-1)//3
    y, _ = actual_prefix(native(10), 57)
    assert 128*1477 < q10 <= 128*y and 1477 % 6 == 1
    assert y == actual_prefix(3*1477, 42)[0] == 7688
    # A genuine record among the earlier indices of H=3, with its own strict prior.
    previous = max(score(j, engines.first(native(j))) for j in range(1, 22))
    assert previous == 82
    branch = scan_target(22, native(22), previous)
    assert branch[:4] == ("crossing", 281, 147, 434153)
    assert residue_visitor(branch[3], (4**22-1)//3) == (17, 6322811335, True)
    assert actual_prefix(3*6322811335, 17)[0] == 434153
    y, _ = actual_prefix(native(22), 295)
    assert y == 173858 and block_witness(y, (4**22-1)//3) == (38635, 1, 57953)
    assert score(22, engines.first(native(22))) == 90
    print("K=22: first crossing at (281,147,434153), ordinary contact at (281,17,434153).")
    # Verify the one local path needed to certify the full catalogue below H=11.
    small_previous = (59, 124, 487, 1140, 3828, 11642, 33944, 99693, 299067, 905350)
    for h, clock in enumerate(small_previous, start=1):
        local = engines.first(native(3**h))
        assert local.clock == clock
        print(f"H={h}, X_(K-1) first hit {local.clock}, odd departures {local.odds}")
    check_record_crossings(engines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("H", type=int, nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.H is not None and args.H >= 0:
        print(json.dumps(decide(args.H), indent=2))
    else:
        parser.error("supply a nonnegative H or --self-test")

"""Classify actual half-exponent exceptions and certify their late trajectories."""

import argparse
import gzip
import time
from functools import lru_cache
from pathlib import Path

from check_powers_of_three import BlockMap, step


BASE_BITS = 17
BASE = 1 << BASE_BITS
Q, P = 306, 485
BASE_LIBRARY = 256


@lru_cache(maxsize=2048)
def coefficient(p):
    return 3**p


def comparison_key(k, t, blocks):
    """The two exact terms of the numerator at t, represented by (exponent, offset)."""
    if t == 0:
        return k, 0
    modulus = 1 << t
    residue = pow(3, k, modulus)
    complete = t - t % blocks.bits
    end, p = blocks.finish(residue, complete)
    for _ in range(t-complete):
        p += end % 2
        end = step(end)
    return k+p, (end << t)-coefficient(p)*residue


def classify(limit, blocks):
    """A representative is the least exponent in its class at the previous clock."""
    previous = 0
    reps = list(range(limit+1))
    short = {}
    long = set()
    late_match = {}
    cap = limit//2
    stages = sorted({min(s, cap) for s in (32, 128, 512, 2048, 8192, 32768)} | {cap})
    for t in stages:
        groups = {}
        for k in reps:
            groups.setdefault(comparison_key(k, t, blocks), []).append(k)
        for group in groups.values():
            for i in range(1, len(group)):
                k = group[i]
                h = k//2
                if t <= h:
                    short[k] = group[0], t
                    continue
                # All earlier members of a possible match at h belong to this
                # final class; each previous class is represented by its least k.
                candidate = None
                if previous < h:
                    key = comparison_key(k, h, blocks)
                    candidate = next((j for j in group[:i]
                                      if comparison_key(j, h, blocks) == key), None)
                if candidate is None:
                    long.add(k)
                    late_match[k] = group[0], t
                else:
                    short[k] = candidate, h
        reps = sorted(group[0] for group in groups.values())
        previous = t
        print(f"Clock {t}: {len(reps)} distinct classes", flush=True)
    long.update(k for k in reps if k)
    assert len(short) + len(long) == limit and short.keys().isdisjoint(long)
    return short, long, late_match


def verify_base():
    # Ordinary induction on n: an actual visit below n closes the step.
    assert (3*BASE+1)**Q <= (1 << P)*BASE**Q and 2*Q > P
    for n in range(2, BASE+1):
        v = n
        while v >= n:
            v = step(v)
    return BASE


def library(limit):
    # Each entry records a clock from a strictly positive, already verified power.
    index = {}
    for j in range(1, limit+1):
        x = 3**j
        t = 0
        while True:
            if x.bit_length() <= 40:
                old = index.get(x)
                if old is None or t < old[1]:
                    index[x] = j, t
            if x == 1:
                break
            x = step(x)
            t += 1
    return index


def late_certificate(k, blocks, index):
    """Find a score witness; also record a genuine late meeting with a small power."""
    high = 3**k
    n, t, odds = high, 0, 0
    mask, bits = blocks.mask, blocks.bits
    ends, slopes, counts = blocks.ends, blocks.slopes, blocks.odds
    min_score = P*k-Q*BASE_BITS
    coarse = 1 << 40
    hit = None
    score = None
    # If an orbit first enters the small range inside a block, the concrete
    # meeting checker may start a little later. The stated witnesses stay exact.
    while score is None or (k > BASE_LIBRARY and hit is None):
        if score is None and Q*t-P*odds >= min_score:
            score = t, odds, n
        if hit is None and k > BASE_LIBRARY and n <= coarse and n in index:
            j, b = index[n]
            assert j < k
            hit = j, t, b, n
        if score is not None and (k <= BASE_LIBRARY or hit is not None):
            break
        if k > BASE_LIBRARY and hit is None and n <= coarse:
            odds += n % 2
            n = step(n)
            t += 1
        else:
            r = n & mask
            odds += counts[r]
            n = (n >> bits)*slopes[r] + ends[r]
            t += bits
    return score, hit


def check_small(limit, short, long):
    for k in range(1, min(limit, 160)+1):
        h = k//2
        path = set()
        x = 3**k
        for _ in range(h+1):
            path.add(x)
            x = step(x)
        found = False
        for j in range(k):
            y = 3**j
            for _ in range(h+1):
                if y in path:
                    found = True
                    break
                y = step(y)
            if found:
                break
        assert found == (k in short) and found != (k in long)


def generate(limit, path):
    start = time.monotonic()
    blocks = BlockMap(16)
    verify_base()
    short, long, exact_late = classify(limit, blocks)
    check_small(limit, short, long)
    print(f"Short {len(short)}, genuinely late {len(long)}, long equal-clock witnesses "
          f"found at later stages {len(exact_late)}", flush=True)
    index = library(BASE_LIBRARY)
    new_long, before_root = 0, 0
    largest = highest = first_new = None
    with gzip.GzipFile(filename=str(path), mode="wb", mtime=0) as cert:
        cert.write(f"CollatzLate v1 {limit} {Q} {P} {BASE_BITS}\n".encode("ascii"))
        for k in range(1, limit+1):
            if k in short:
                j, t = short[k]
                line = f"S {j} {t}"
            else:
                (t, p, end), hit = late_certificate(k, blocks, index)
                assert Q*(t+BASE_BITS) >= P*(k+p)
                before_root += end > 2
                record = (k, t, p, end, hit)
                if largest is None or t > largest[1]:
                    largest = record
                highest = record
                if k > 65536:
                    new_long += 1
                    if first_new is None:
                        first_new = record
                if hit:
                    j, a, b, z = hit
                    assert max(a, b) > k//2
                    line = f"L {t} {p} {j} {a} {b} {z}"
                else:
                    line = f"L {t} {p}"
            cert.write((line+"\n").encode("ascii"))
    print("Late exponents above the prior cutoff:", new_long, flush=True)
    print("Score witnesses ending above 2:", before_root, flush=True)
    print("First new, highest, longest:", first_new, highest, largest, flush=True)
    print(f"Generated {limit} certificates in {time.monotonic()-start:.1f} s.", flush=True)


def from_state(n, t, blocks):
    end, p = blocks.finish(n, t - t % blocks.bits)
    for _ in range(t % blocks.bits):
        p += end % 2
        end = step(end)
    return end, p


def root_tail(x):
    """First visit to 1, including the exact number of odd departures."""
    t = p = 0
    while x != 1:
        p += x % 2
        x = step(x)
        t += 1
    return t, p


def verify(path):
    # A different block length replays the positive conclusions. To check
    # negative labels, collapse short edges into earlier roots and use first
    # arrival times as a necessary filter before testing any actual endpoint.
    start = time.monotonic()
    blocks = BlockMap(13)
    verify_base()
    verified = 0
    roots = {(0, 0): [0]}
    late = candidate_tests = 0
    with gzip.open(path, "rt", encoding="ascii") as cert:
        name, version, bound, q, p, b = cert.readline().split()
        assert (name, version, int(q), int(p), int(b)) == ("CollatzLate","v1",Q,P,BASE_BITS)
        for k, line in enumerate(cert, 1):
            mode, *fields = line.split()
            args = list(map(int, fields))
            if mode == "S":
                j, t = args
                assert 0 <= j < k and 0 <= t <= k//2
                assert comparison_key(k, t, blocks) == comparison_key(j, t, blocks)
            else:
                assert mode == "L" and len(args) in (2, 6)
                t, count = args[:2]
                assert t >= 0
                assert Q*(t+BASE_BITS) >= P*(k+count)
                if len(args) == 6:
                    j, a, b, z = args[2:]
                    assert 0 < j < k and a >= 0 and b >= 0
                    assert max(a, b) > k//2
                    if a < t:
                        at_join, p1 = from_state(3**k, a, blocks)
                        end, p2 = from_state(at_join, t-a, blocks)
                        observed_count = p1+p2
                    else:
                        end, observed_count = from_state(3**k, t, blocks)
                        at_join, _ = from_state(end, a-t, blocks)
                    assert at_join == z == from_state(3**j, b, blocks)[0]
                else:
                    end, observed_count = from_state(3**k, t, blocks)
                assert observed_count == count
                if end > 2:
                    tail, tail_odds = root_tail(end)
                    terminal = t+tail, k+count+tail_odds
                else:
                    arrival, odd = root_tail(3**k)
                    terminal = arrival, k+odd
                prior = roots.setdefault(terminal, [])
                if prior:
                    deadline = k//2
                    key = comparison_key(k, deadline, blocks)
                    for j in prior:
                        assert comparison_key(j, deadline, blocks) != key
                        candidate_tests += 1
                prior.append(k)
                late += 1
            verified = k
    assert verified == int(bound)
    print(f"Independently replayed {verified} positive exponents, including {late} true late cases.")
    print(f"Terminal classes needed {candidate_tests} explicit deadline comparisons.")
    print(f"Elapsed: {time.monotonic()-start:.1f} s.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate","verify"))
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--limit", type=int, default=100000)
    options = parser.parse_args()
    if not __debug__:
        parser.error("Use standard Python so exact verification assertions are enabled.")
    if options.action == "verify":
        verify(options.certificate)
    elif options.limit > 0:
        generate(options.limit, options.certificate)
    else:
        parser.error("The exponent limit must be positive.")

"""Finite power-orbit certificates. Only integer arithmetic is used for the replay."""

import argparse
import gzip
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path


def step(x):
    return (3*x + 1)//2 if x & 1 else x//2


def literal(x, t):
    q = 0
    for _ in range(t):
        q += x & 1
        x = step(x)
    return x, q


class Blocks:
    def __init__(self, bits=12, chunks=16):
        self.bits, self.chunks = bits, chunks
        self.size = bits*chunks
        self.mask = (1 << bits) - 1
        self.wide_mask = (1 << self.size) - 1
        self.rows = [literal(r, bits) for r in range(1 << bits)]
        self.powers = [3**q for q in range(self.size+1)]

    def block(self, x):
        low = x & self.wide_mask
        q = 0
        for _ in range(self.chunks):
            y, p = self.rows[low & self.mask]
            low = (low >> self.bits)*self.powers[p] + y
            q += p
        return (x >> self.size)*self.powers[q] + low, q

    def advance(self, x, t):
        q = 0
        for _ in range(t//self.size):
            x, p = self.block(x)
            q += p
        for _ in range((t % self.size)//self.bits):
            y, p = self.rows[x & self.mask]
            x = (x >> self.bits)*self.powers[p] + y
            q += p
        x, p = literal(x, t % self.bits)
        return x, q+p

    def hit(self, x, cap):
        """Stop on the first hit, or fail explicitly at the prescribed cutoff."""
        t = q = 0
        while t+self.size <= cap:
            y, p = self.block(x)
            if y <= 2:
                break
            x, t, q = y, t+self.size, q+p
        while x != 1 and t < cap:
            q += x & 1
            x = step(x)
            t += 1
        assert x == 1, ("first hit not certified within the cutoff", cap)
        return t, q

    @lru_cache(maxsize=2048)
    def affine_key(self, k, t):
        residue = pow(3, k, 1 << t)
        y, p = self.advance(residue, t)
        return k+p, (y << t)-3**p*residue


def first_meeting(blocks, k, j, tau_k, tau_j):
    """Between two verified orbits, align the time remaining until the first 1."""
    a, b = max(0, tau_k-tau_j), max(0, tau_j-tau_k)
    x, p = blocks.advance(3**k, a)
    y, q = blocks.advance(3**j, b)
    while x != y and a+blocks.size <= tau_k:
        high, hp = blocks.block(x)
        low, lp = blocks.block(y)
        if high == low:
            break
        x, y = high, low
        a, b, p, q = a+blocks.size, b+blocks.size, p+hp, q+lp
    while x != y and a < tau_k:
        p += x & 1
        q += y & 1
        x, y = step(x), step(y)
        a += 1
        b += 1
    assert x == y and b <= tau_j
    return a, b, p, q, x, 2*(k-j+p-q)-(a-b)


def fixed_seeds(blocks):
    x, p = literal(27, 64)
    y, q = literal(9, 7)
    assert (x, y, p, q, 2*(1+p-q)-(64-7)) == (20, 20, 40, 5, 15)
    x, p = literal(3**1998, 319)
    y, q = literal(3**1994, 319)
    assert x == y and q-p == 4
    assert blocks.advance(3**1998, 319) == (x, p)
    # Exact exponents in I(1) and I(2) are used only after the hits are known.
    assert blocks.hit(3, 8) == (5, 2) and blocks.hit(9, 32) == (13, 6)
    print(f"319-step certificate: odd counts {p}, {q}; meeting bit length {x.bit_length()}.")


def first_seed_lift(blocks):
    k = 2**62 + 3
    h = 505
    high = pow(3, k, 1 << h)
    low = pow(3, k-1, 1 << h)
    end, odd = literal(high, h)
    other, below = literal(low, h)
    assert high == 3*low and end == other and (odd, below) == (254, 255)
    assert pow(3, 1 << 503, 1 << 505) == 1
    # Every possible earlier exponent by H=504 has gap <=504 and a balanced
    # simultaneous meeting by short_rigidity and exponent_gap.
    key = blocks.affine_key(k, 504)
    assert all(blocks.affine_key(k-d, 504) != key for d in range(1, 505))
    key = blocks.affine_key(k, 505)
    gaps = [d for d in range(1, 506) if blocks.affine_key(k-d, 505) == key]
    assert gaps == [1, 6, 9, 13]
    for n in (1, 2, 3, 4, 8, 12, 64):
        s = (n & -n).bit_length()-1
        e = 3 + (n << 62)
        r = pow(3, e, 1 << (64+s+1))
        v = pow(3, e-1, 1 << (7+s+1))
        high, _ = literal(r, 64)
        low, _ = literal(v, 7)
        assert (high-low) % (1 << (s+1)) == 1 << s
    print("First eligible short clock for 2^62+3:", h, "earlier gaps:", gaps)


def fifteen_cap(blocks):
    """Exact closure from exponent zero, allowing arbitrarily late meeting clocks."""
    scores, times, reachable = [0], [0], [0]
    peak, cap = 0, 15
    k = 1
    while 2*k < 5*(peak + cap):
        t, q = blocks.hit(3**k, 12*k+8192)
        I = 2*k + 2*q - t
        scores.append(I)
        times.append(t)
        # All preceding listed powers already reach 1. A meeting exists with
        # any of them, and its defect is exactly this difference of scores.
        if I <= peak + cap:
            assert any(0 < I - scores[j] <= cap for j in reachable)
            reachable.append(k)
            peak = max(peak, I)
        k += 1
    assert k == 255 and peak == 87
    assert reachable == [j for j in range(57) if j not in {22, 25, 47, 51, 53}]
    assert scores[22] == 72 and max(scores[:22]) == scores[21] == 45
    assert first_meeting(blocks, 22, 21, times[22], times[21]) == (216,113,119,55,182,27)
    print("Cap 15: 52 reachable exponents, largest 56; first omitted 22 requires D >= 27.")


def small_reference_paths(limit, height):
    """Keep the actual states and first clocks of independently verified powers."""
    library = {}
    for j in range(1, limit+1):
        path = []
        x, t, q = 3**j, 0, 0
        while x != 1 and t < 12*j+8192:
            if x <= height:
                path.append((x, t, q))
            q += x & 1
            x = step(x)
            t += 1
        assert x == 1
        # Update only after independently reaching 1.
        for y, b, v in path + [(1, t, q)]:
            if y not in library or b < library[y][1]:
                library[y] = j, b, v
    return library


def search_seed_neighbours(blocks):
    height = 1 << 40
    library = small_reference_paths(64, height)
    for e in range(12, 22):
        k = 3 + (1 << e)
        x, a, p = 3**k, 0, 0
        deadline = 12*k+8192
        while a <= deadline and x not in library:
            if x > (height << blocks.size) and a+blocks.size <= deadline:
                # None of the skipped states can be <= height.
                x, q = blocks.block(x)
                a += blocks.size
                p += q
            else:
                p += x & 1
                x = step(x)
                a += 1
        assert a <= deadline and x in library, ("no certificate before cutoff", k)
        j, b, q = library[x]
        D = 2*(k-j+p-q)-(a-b)
        assert D > 0
        print("Fixed branch:", k, j, a, b, p, q, x, D, flush=True)


def census(blocks, certificate):
    times, counts, scores = [0], [0], [0]
    maximum = holder = 0
    records = []
    with gzip.open(certificate, "rt", encoding="ascii") as f:
        assert f.readline().split() == ["CollatzLate", "v1", "100000", "306", "485", "17"]
        for k, line in enumerate(f, 1):
            kind, *fields = line.split()
            if kind == "S":
                j, t = map(int, fields)
                assert 0 <= j < k and t <= k//2 and t < times[j]
                assert blocks.affine_key(k, t) == blocks.affine_key(j, t)
                tau, odd = times[j], counts[j]-(k-j)
            else:
                assert kind == "L"
                # Ignore the supplied stopping and meeting data for this row.
                tau, odd = blocks.hit(3**k, 12*k+8192)
            assert 0 <= odd <= tau
            times.append(tau)
            counts.append(odd)
            I = 2*k+2*odd-tau
            scores.append(I)
            if I > maximum:
                records.append((I-maximum, k, holder, I, maximum))
                maximum, holder = I, k
    assert len(times) == 100001
    record = max(records)
    assert (len(records), len(set(scores)), maximum, holder) == (273, 314, 199883, 99795)
    assert record == (3363, 88519, 87402, 178646, 175283)
    print("Verified exponents:", len(times)-1, "records:", len(records),
          "distinct I:", len(set(scores)), "final maximum:", maximum, "at", holder)
    print("Largest record increment (increment, k, previous record, I(k), I(j)):", record)
    for gap, k, j, I, old in dict.fromkeys((record, records[-1])):
        pair = first_meeting(blocks, k, j, times[k], times[j])
        assert pair[-1] == gap
        print("Record certificate (k,j,a,b,p,q,endpoint,D):", (k, j, *pair))
    k = record[1]
    pair = first_meeting(blocks, k, k-1, times[k], times[k-1])
    assert pair[-1] == scores[k]-scores[k-1] >= record[0]
    assert pair == (682162, 669319, 341882, 333780, 182, 3363)
    print("Adjacent record certificate:", (k, k-1, *pair))
    # Select positive-gain parents only after verifying all terminal paths.
    record_values = [0]
    for I in scores[1:]:
        parent = bisect_left(record_values, I) - 1
        assert parent >= 0 and 0 < I-record_values[parent] <= record[0]
        if I > record_values[-1]:
            record_values.append(I)
    assert min(scores[3:]) > scores[1]
    return records


def large_power(blocks):
    k, j = 1024001, 2
    tau, odd = blocks.hit(3**k, 8000000)
    lower_tau, lower_odd = blocks.hit(3**j, 32)
    pair = first_meeting(blocks, k, j, tau, lower_tau)
    assert pair[-1] == 2*(k-j+odd-lower_odd)-(tau-lower_tau)
    assert pair == (7823396, 7, 3912015, 5, 20, 2048629)
    print("Large positive-D certificate (k,j,a,b,p,q,endpoint,D):", (k, j, *pair))
    print("Larger-power first hit and odd count:", tau, odd)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--census", action="store_true")
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--seed-neighbours", action="store_true")
    parser.add_argument("--bits", type=int, default=12)
    parser.add_argument("--chunks", type=int, default=16)
    certificate = Path(__file__).with_name("late-powers-100000.txt.gz")
    if not certificate.is_file():
        certificate = certificate.parent/"late-exponent-replay"/certificate.name
    parser.add_argument("--certificate", type=Path, default=certificate)
    args = parser.parse_args()
    blocks = Blocks(args.bits, args.chunks)
    fixed_seeds(blocks)
    first_seed_lift(blocks)
    fifteen_cap(blocks)
    if args.census:
        census(blocks, args.certificate)
    if args.large:
        large_power(blocks)
    if args.seed_neighbours:
        search_seed_neighbours(blocks)

"""Exact, independent-clock sibling searches using actual powers of three."""

import argparse
import gzip
from bisect import bisect_left
from collections import Counter
from pathlib import Path


def valuation(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def shortcut(n):
    return (3*n+1) >> 1 if n & 1 else n >> 1


def counted(n, steps):
    odds = 0
    for _ in range(steps):
        odds += n & 1
        n = shortcut(n)
    return n, odds


def odd_step(x):
    assert x > 0 and x & 1
    numerator = 3*x + 1
    a = valuation(numerator)
    return numerator >> a, a


def representative(x):
    while x % 8 == 5:
        x = (x-1)//4
    return x


def fingerprint(x):
    # Every potential match is resolved by equality of the full integers.
    return (x.bit_length() << 64) | (x & ((1 << 64)-1))


def reference(j, cap):
    """Return the index only after its reference orbit has reached 1."""
    index = {}
    x, b, n = 3**j, 0, 0
    while x != 1 and b <= cap:
        key, s = odd_step(x)
        index.setdefault(fingerprint(key), []).append((j, b, n, s))
        x, b, n = key, b+s, n+1
    assert x == 1 and b <= cap, ("earlier orbit not verified", j)
    return index, b, n


def search(k, index, cap):
    """Return clocks and counts before computing any high first hit or score."""
    x, a, p = 3**k, 0, 0
    while a <= cap and x != 1:
        key, alpha = odd_step(x)
        entries = index.get(fingerprint(key), ())
        for j, b, q, beta in reversed(entries):
            if key.bit_length() <= 64:
                # On this range the stored fingerprint contains the entire key.
                y = ((key << beta)-1)//3
            else:
                y, old_q = counted(3**j, b)
                assert old_q == q
                if odd_step(y)[0] != key:
                    continue
            assert odd_step(y) == (key, beta)
            assert (alpha-beta) % 2 == 0
            A = a+1+max(0, alpha-beta)
            B = b+1+max(0, beta-alpha)
            state = key << (min(alpha, beta)-1)
            return (j, a, b, x, y, key, alpha, beta, A, B, p+1, q+1, state)
        x, a, p = key, a+alpha, p+1
    return None


def branches(limit):
    summary = Counter()
    for k in range(2, limit+1):
        z = 3**k
        e = 1 if k % 2 == 0 else 2
        w = (z+1) >> e
        assert z+1 == (w << e) and w % 2 == 1
        assert counted(z, e) == (3**e*w-1, e)
        assert counted(z//3, e)[0] == w
        if e == 1:
            x = (3*z+1)//4
            d = valuation(k)
            u = (x-1) >> d
            assert u % 2 == 1 and 4*(x-1) == 3*(z-1)
            assert counted(z, 2)[0] == x and counted(z//3, 2)[0] == x+1
            B = 3**(d//2)*u
            if d % 2 == 0:
                p = valuation(B+3)
                h = (B+3) >> p
                g = 3**(p-1)*h
                end = d+p+4
                high, _ = counted(z, end)
                low, _ = counted(z//3, end)
                if g % 4 == 3:
                    small = (g-1)//2
                    assert counted(z, end-1)[0] == small
                    assert counted(z//3, end-3)[0] == 4*small+1
                    assert high == low == (3*g-1)//4
                    summary["even: forced sibling"] += 1
                else:
                    base = (g-1)//4
                    assert base % 3 == 2 and (high, low) == (base, 9*base+2)
                    summary["even: reversed transfer"] += 1
            else:
                p = valuation(2*B+2)
                h = (2*B+2) >> p
                assert counted(z, d+1+p)[0] == 3**p*h-1
                assert counted(z//3, d+1+p)[0] == h
                summary["even: unlike runs"] += 1
        else:
            d = valuation(k+1)
            n = (3*z-1) >> (d+2)
            assert 3*z-1 == n << (d+2) and n % 2 == 1
            B = 3**(d//2)*n
            c = 1 if d & 1 else 2
            high, low = counted(z, d+2)[0], counted(z//3, d+2)[0]
            assert (high, low) == (3*B+c, B+c)
            assert B % 4 == ((-1)**(d//2)*((k+1) >> d)) % 4
            assert (shortcut(high) & 1) == (B % 4 == 3)
            assert (shortcut(low) & 1) == (B % 4 == 1)
            if c == 1 and B % 32 == 5:
                v = B//32
                assert counted(high, 4)[0] == 6*v+1
                assert counted(low, 2)[0] == 24*v+5
                assert counted(high, 5)[0] == counted(low, 5)[0] == 9*v+2
                summary["odd: forced sibling, d odd"] += 1
            elif c == 2 and B % 128 == 49:
                v = B//128
                assert counted(high, 6)[0] == 18*v+7
                assert counted(low, 4)[0] == 72*v+29
                assert counted(high, 7)[0] == counted(low, 7)[0] == 27*v+11
                summary["odd: forced sibling, d even"] += 1
            else:
                summary["odd: other split"] += 1
    print("Initial branch counts:", dict(summary), flush=True)


def distance_failure():
    keys, raw = set(), set()
    times = []
    for j in range(22):
        n, t = 3**j, 0
        while n != 1:
            raw.add(n)
            if n & 1:
                keys.add(representative(n))
            n, t = shortcut(n), t+1
        raw.add(1)
        times.append(t)
    keys.add(1)
    ordered = sorted(keys)
    x, a = 3**22, 0
    before = {}
    while True:
        r = representative(x)
        i = bisect_left(ordered, r)
        distance, nearest = min((abs(r-v), v) for v in ordered[max(0,i-1):i+1])
        before[a] = (x, r, distance, nearest)
        if distance == 0:
            break
        x, h = odd_step(x)
        a += h
        assert a <= 1000
    assert max(times) == 173 and a == 213
    assert before[184] == (17813, 1113, 2, 1111)
    assert before[190] == (835, 835, 12, 823)
    x, a = 3**22, 0
    while x not in raw:
        x = shortcut(x)
        a += 1
        assert a <= 1000
    assert (a, x) == (216, 182)
    print("Earliest 22 against all earlier powers: sibling clock 213, raw clock 216; longest earlier path 173.")


def opposing_runs():
    """Realize each prescribed opposed run by an actual even exponent."""
    for r in range(2, 65):
        modulus = 1 << (r+3)
        target = (1 << (r+2))-5
        j, value, generator = 0, 3, 9
        for bit in range(r):
            if (value ^ target) & (1 << (bit+3)):
                j += 1 << bit
                value = value*generator % modulus
            generator = generator*generator % modulus
        k = 2*j + (1 << (r+1))
        assert k >= 2*(r+2) and pow(3, k+1, modulus) == target
        horizon = r+2
        def signature(e):
            residue = pow(3, e, 1 << horizon)
            end, odds = counted(residue, horizon)
            return e+odds, (end << horizon) - 3**odds*residue
        high = signature(k)
        assert high[0]-k == horizon-1
        assert all(signature(k-gap) != high for gap in range(1, horizon+1))


def record_test(k, cap):
    if k == 22:
        assert counted(3**k, 4)[0] == 9*5883948677-1
        assert counted(3**(k-1), 4)[0] == 5883948677
    if k == 88519:
        power = 3**k
        assert valuation(k+1) == 3
        B = 3*((3*power-1) >> 5)
        assert B % 32 == 15
        assert counted(power, 5)[0] == 3*B+1 and counted(power//3, 5)[0] == B+1
        assert counted(power, 6)[0] % 2 == 1 and counted(power//3, 6)[0] % 2 == 0
    refs, tau_low, odds_low = reference(k-1, cap)
    result = search(k, refs, cap)
    assert result is not None, ("no sibling found by the cutoff", k, cap)
    j, a, b, x, y, key, alpha, beta, A, B, odd_A, odd_B, state = result
    assert x != y and state == counted(x, A-a)[0] == counted(y, B-b)[0]
    assert (a,b,x,y,alpha,beta,A,B,odd_A,odd_B,state) == {
        22:(213,112,485,121,4,2,216,113,119,55,182),
        88519:(682161,669316,121,485,2,4,682162,669319,341882,333780,182),
    }[k]
    # Up to this point neither the higher hitting time nor its score was used.
    tau = A + tau_low-B
    odds = odd_A + odds_low-odd_B
    I = 2*k+2*odds-tau
    print("Sibling certificate (k,j,a,b,x,y,alpha,beta,A,B,high odds,low odds,state):",
          (k,j,a,b,x,y,alpha,beta,A,B,odd_A,odd_B,state), flush=True)
    print("Verified higher first hit, odds and score:", tau, odds, I, flush=True)
    return I


def prior_scores(last, path):
    from check_power_surplus import Blocks
    blocks = Blocks(12, 16)
    times, counts, scores = [0], [0], [0]
    with gzip.open(path, "rt", encoding="ascii") as f:
        assert f.readline().split()[:3] == ["CollatzLate", "v1", "100000"]
        for k, line in enumerate(f, 1):
            if k > last:
                break
            kind, *fields = line.split()
            if kind == "S":
                j, t = map(int, fields)
                assert 0 <= j < k and t < times[j]
                assert blocks.affine_key(k, t) == blocks.affine_key(j, t)
                tau, odds = times[j], counts[j]-(k-j)
            else:
                assert kind == "L"
                tau, odds = blocks.hit(3**k, 12*k+8192)
            times.append(tau)
            counts.append(odds)
            scores.append(2*k+2*odds-tau)
    assert len(scores) == last+1
    return scores, times


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--records", action="store_true")
    parser.add_argument("--prior-maxima", action="store_true")
    default = Path(__file__).with_name("late-powers-100000.txt.gz")
    if not default.is_file():
        default = default.parent/"late-exponent-replay"/default.name
    parser.add_argument("--certificate", type=Path, default=default)
    args = parser.parse_args()
    branches(4096)
    distance_failure()
    opposing_runs()
    if args.records or args.prior_maxima:
        scores = {k:record_test(k, 12*k+8192) for k in (22, 88519)}
        assert scores == {22:72, 88519:178646}
        if args.prior_maxima:
            prior, clocks = prior_scores(88518, args.certificate)
            for k in scores:
                previous = max(prior[:k])
                print("Record check (k, previous maximum, actual gain, longest earlier clock):",
                      (k, previous, scores[k]-previous, max(clocks[:k])), flush=True)
                assert scores[k]-previous == {22:27, 88519:3363}[k]

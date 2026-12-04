"""Exact fixed-input Collatz detours and the exhaustive two-clock test at 318."""

from array import array
from fractions import Fraction
import sys


def counted(n, steps):
    odds = 0
    for _ in range(steps):
        bit = n % 2
        odds += bit
        n = (3*n + 1)//2 if bit else n//2
    return n, odds


def rational_counted(value, steps):
    odds = 0
    for _ in range(steps):
        bit = value.numerator % 2
        odds += bit
        value = (3*value + 1)/2 if bit else value/2
    return value, odds


def long_rise():
    B = 7861099
    assert counted(-1, 35) == (-1, 35)
    assert counted(-B, 34) == (-1, 7)
    assert counted(-7, 357) == (-7, 238)
    assert counted(2 - 9*B, 356) == (-7, 210)
    for v in range(3, 3*128 + 1, 3):
        z = (v << 357) - 1
        u = ((3**28*v) << 356) - B
        assert z % 3 == u % 3 == 2 and u > 0
        assert counted(z, 35)[0] == counted(u, 34)[0] == (3**35*v << 322) - 1
        assert counted(9*z + 2, 357)[0] == counted(9*u + 2, 356)[0] == 3**240*v - 7
    for a in range(3, 81):
        for v in range(3, 198, 6):
            z = (v << a) - 1
            if (3**a*v - 1) % 4 == 0:
                u = (9*v << (a - 3)) - 1
                assert counted(z, a + 2)[0] == counted(u, a - 1)[0]
                assert counted(9*z + 2, 3)[0] == 9*u + 2


def positive_cores(horizon):
    """Enumerate the positive first integers w, using exact size bounds."""
    limit = 1 << 23
    qmax = (horizon + 4)//2
    delay = 0
    while 3**delay < 3*(limit + 1)*2**delay:
        delay += 1
    assert limit * 2**(delay + 4) * 3**qmax > 4**qmax
    lengths, counts = array("H", [0])*limit, array("H", [0])*limit
    cores = []
    for w in range(2, limit):
        x, length, q = w, 0, 0
        while x >= w and length < 10000:
            if x % 2:
                q += 1
                x = (3*x + 1)//2
            else:
                x //= 2
            length += 1
        assert x < w
        length += lengths[x]
        q += counts[x]
        lengths[w], counts[w] = length, q
        score = 2*q - length
        if (w % 3 != 2 and q <= qmax and score >= 4
                and 3**(score-4) >= 3*(w+1)*2**(score-4)):
            cores.append((w, length, q, score))
    return cores


def template(w, length, q, score, n, r, d):
    """n/3^r is the upper rational immediately before its d-step tail to w."""
    h = score - d - 3
    p, A = r + 2, 2*3**r - n
    if A % 3 != pow(2, (1-h) % 2, 3):
        return None
    lower, k, L = -A, p, 0
    while k:
        if lower % 2:
            k -= 1
            lower = (lower + 3**k)//2
        else:
            assert lower != 0
            lower //= 2
        L += 1
    if lower:
        return None
    return (w, length, q, d, p, A, h, L)


def reverse_words(cores):
    """Start at w, use each possible inverse step, and prune by real size."""
    found = set()
    nodes = 0
    for w, length, q, score in cores:
        stack = [(2*w - 1, 1, 1)]
        while stack:
            n, r, d = stack.pop()
            nodes += 1
            den = 3**r
            if n <= -den:
                result = template(w, length, q, score, n, r, d)
                if result is not None:
                    found.add(result)
            remaining = score - 4 - d
            if remaining <= 0 or 3*(n + den)*2**remaining > 3**remaining*den:
                continue
            stack.append((2*n, r, d + 1))
            stack.append((2*n - den, r + 1, d + 1))
    return found, nodes


def forward_words(cores):
    """Independent enumeration by total length, odd count, and affine offset."""
    found = set()
    for w, length, q, score in cores:
        for d in range(1, score - 3):
            for r in range(1, d):
                den = 3**r
                threshold = (w << d) + den
                if ((3**r - (1 << r)) << (d-r)) < threshold:
                    continue
                stack = [(0, r, 0)]
                while stack:
                    i, left, offset = stack.pop()
                    if i == d:
                        n = (w << d) - offset
                        if left == 0 and n <= -den:
                            result = template(w, length, q, score, n, r, d)
                            if result is not None:
                                found.add(result)
                        continue
                    upper = 3**left*offset + ((3**left - (1 << left)) << (d-left))
                    if upper < threshold:
                        continue
                    # The last forward bit is odd, since w is the first integer.
                    if left and (left > 1 or i == d-1):
                        stack.append((i+1, left-1, 3*offset + (1 << i)))
                    if d-i > left and i < d-1:
                        stack.append((i+1, left, offset))
    return found


def exponent_class(p, A, h):
    """Lift the discrete logarithm of the required unit modulo 3^(p+1)."""
    target = A + 2*3**p
    e = 0 if target % 3 == 1 else 1
    for k in range(1, p+1):
        modulus = 3**(k+1)
        stride = 2*3**(k-1)
        options = [x for x in (e, e+stride, e+2*stride) if pow(2, x, modulus) == target % modulus]
        assert len(options) == 1
        e = options[0]
    period = 2*3**p
    return (e+h) % period, period


def verify_example():
    p, A = 36, 2591028360764386834
    beta = Fraction(-A, 3**p)
    assert rational_counted(beta, 61) == (0, p)
    assert rational_counted(9*beta + 2, 42) == (389191, 34)
    assert counted(389191, 273) == (2, 161) and counted(2, 318) == (2, 159)
    assert exponent_class(p, A, 3) == (134794347044277887, 300189270593998242)
    R, C = 5972277415226550926, 388754480226567440
    for v in range(64):
        u = R + (3*v << 61)
        core = C + 3**37*v
        assert u % 3 == 2 and counted(u, 61) == (core, 36)
        assert counted(9*u + 2, 42) == (389191 + (core << 19), 34)
        assert counted(389191 + (v << 273), 273)[0] == counted(2 + (9*v << 318), 318)[0]


def fixed_large_meeting(m, bits, chunks):
    """First upper meeting with a power of two after the known lower hit."""
    assert m >= 3 and m % 2
    # Before and at lower time m the upper states are 9*3^(i//2)*2^(m-i)
    # plus 1 (i odd) or 2 (i even). None is a power of two for this m.
    x = 3**((m+3)//2) + 1
    block = bits*chunks
    small_mask, large_mask = (1 << bits) - 1, (1 << block) - 1
    table = [counted(r, bits) for r in range(1 << bits)]
    powers = [3**q for q in range(block+1)]
    elapsed = total_odd = 0
    while elapsed < 50_000_000:
        low = x & large_mask
        q = 0
        for _ in range(chunks):
            endpoint, odds = table[low & small_mask]
            low = (low >> bits)*powers[odds] + endpoint
            q += odds
        after = (x >> block)*powers[q] + low
        if after.bit_count() == 1:
            for _ in range(block+1):
                if x.bit_count() == 1:
                    j = x.bit_length()-1
                    assert j <= m
                    return m+elapsed, m-j, j, total_odd
                total_odd += x % 2
                x = (3*x + 1)//2 if x % 2 else x//2
                elapsed += 1
            raise AssertionError("The last block did not replay.")
        x = after
        elapsed += block
        total_odd += q
    raise AssertionError("Large meeting was not reached within the search limit.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verification requires Python assertions.")
    if len(sys.argv) > 1:
        if len(sys.argv) != 4 or sys.argv[1] != "--fixed-large":
            raise SystemExit("Usage: check_pointwise_descent.py [--fixed-large bits chunks]")
        result = fixed_large_meeting(2048001, int(sys.argv[2]), int(sys.argv[3]))
        assert result == (9871400, 2047998, 3, 3912015)
        print(result)
        raise SystemExit(0)
    long_rise()
    verify_example()
    horizon = 318
    cores = positive_cores(horizon)
    results, nodes = reverse_words(cores)
    assert results == forward_words(cores)
    assert len(cores) == 361 and nodes == 1402357 and len(results) == 15
    assert {2*q-4 for _, _, q, _, _, _, _, _ in results} == {horizon}
    print(f"Checked positive integers below 2^23, {len(cores)} admissible cores, "
          f"{nodes} inverse nodes, and {len(results)} templates.")
    print("m residue, m period, saved lower steps, denominator exponent, intercept numerator")
    classes = set()
    for w, length, q, d, p, A, h, L in sorted(results):
        beta = Fraction(-A, 3**p)
        assert rational_counted(beta, L) == (0, p)
        assert rational_counted(9*beta + 2, d) == (w, p-2)
        assert counted(w, length-1) == (2, q)
        residue, period = exponent_class(p, A, h)
        assert pow(2, (residue-h) % period, 3**(p+1)) == (A+2*3**p) % 3**(p+1)
        classes.add((residue, period))
        print(residue, period, h, p, A)
    common_period = 2*3**38
    residues = {x for r, period in classes for x in range(r, common_period, period)}
    assert len(classes) == 15 and len(residues) == 40
    assert all(x % 18 == 17 for x in residues)
    assert all(row[7] < 100 and row[3] < 100 for row in results)
    print(f"{len(classes)} class descriptions give {len(residues)} distinct residues "
          f"modulo {common_period}.")

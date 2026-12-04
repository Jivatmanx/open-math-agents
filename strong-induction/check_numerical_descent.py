"""Exact replay for the Collatz descent ordered by the value of the witness."""

MODULUS = 1 << 128
PERIOD = 1 << 126
CUTOFF = 1 << 64


def val2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def step(n):
    return (3*n+1)//2 if n & 1 else n//2


def land(n, steps):
    for _ in range(steps):
        n = step(n)
    return n


def first(n, cap):
    for t in range(cap+1):
        if n == 1:
            return t
        n = step(n)
    raise ArithmeticError("First hit not found by the claimed time.")


def least_exponent(target):
    """Unique exponent in [0, 2^126) for targets congruent to 11 mod 16."""
    assert target%16 == 11
    e = 3
    for b in range(4, 128):
        mask = (1 << (b+1))-1
        if (pow(3, e, mask+1)-target) & mask:
            e += 1 << (b-2)
        assert pow(3, e, mask+1) == target & mask and e < 1 << (b-1)
    assert e < PERIOD and pow(3, e, MODULUS) == target % MODULUS
    return e


def discrete_logs():
    base = least_exponent(-5)
    assert base == 59930493686213881229763289467710881035
    assert base > CUTOFF
    rows = []
    for r in range(7, 43):
        D = 5*3**(2*r-1)-8**r
        target = (-5+3*8**r*pow(9**r, -1, MODULUS)) % MODULUS
        e = least_exponent(target)
        assert e > CUTOFF
        assert (pow(3, e+2*r-1, MODULUS)+D) % MODULUS == 0
        rows.append((r, e))
    assert min(rows, key=lambda pair: pair[1]) == (40, 447540874838895917317923520165461259)
    assert pow(3, PERIOD, MODULUS) == 1
    assert pow(3, PERIOD//2, MODULUS) == 1+(1 << 127)
    return base, rows


def example():
    k, v = 252, 268567147
    X = 3**k*v
    z = v << (2*k-1)
    h = val2(X+5)
    r = h//3
    W = 9**r*((X+5) >> h)
    j = val2(W-3)
    B = (W-3) >> j
    Y = 3**(j-2)*B
    a = (Y-1)//4
    assert (h,r,j,Y%4,a%3) == (21,7,4,1,2)
    assert v%3 == 1 and 12*a < z
    assert land(X,h) == W-5 and land(81*X-1,h) == W-7
    assert (land(W-5,j),land(W-7,j)) == (3*Y-1,Y-1)
    assert (land(X,h+j+2),land(81*X-1,h+j+2)) == (9*a+2,a)
    assert first(a,2236) == 2236 and first(z,620) == 620 and first(v,117) == 117
    # The interval construction for m=k+4 has selector 4 on this v.
    N, s = 433, 77
    u, rem = divmod((v << N)-(1 << s), 3)
    assert rem == 0 and u%3 == 2 and 12*u < z
    assert land(u,N) == v and land(9*u+2,N) == 81*X-1
    return a.bit_length(), z.bit_length()


def arithmetic_checks():
    for j in range(2, 40):
        for B in range(3, 123, 6):
            W = (B << j)+3
            Y = 3**(j-2)*B
            lo, hi = land(W-7,j), land(W-5,j)
            assert (hi,lo) == (3*Y-1,Y-1)
            a = Y//4
            after = (land(hi,2),land(lo,2))
            if Y%4 == 1:
                assert after == (9*a+2,a) and a%3 == 2
            else:
                assert after == (3*a+2,3*a+2)
    # Check the height-128 cutoff, and the small endpoint of the size argument.
    assert max(val2(3**k+5) for k in range(255)) == 10
    for r in range(7,43):
        D = 5*3**(2*r-1)-8**r
        assert D >= 5 and D%2 == 1 and D%3 != 0 and D < 2**(4*r)
    # Rational constant comparisons in the large-k proof, independent of logs.
    assert 3*67*4*3*2 < 302*2**4
    assert (1 << 22)*64**4 < 1 << 63


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all certificates are checked.")
    base, rows = discrete_logs()
    print("target  least exponent modulo 2^126")
    print(f"-5  {base}")
    for r,e in rows:
        print(f"r={r:2d}  {e}")
    bits = example()
    arithmetic_checks()
    print("All 37 exponent certificates exceed 2^64; the smallest anchor is r=40.")
    print(f"Example uses {bits[0]}- and {bits[1]}-bit inputs a,z with first hits 2236 and 620.")

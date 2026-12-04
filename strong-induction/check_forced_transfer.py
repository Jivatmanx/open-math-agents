"""Exact, fixed-input checks for the directed transfer and the two odd clocks."""

from collections import Counter
from fractions import Fraction


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def endpoint(x, t):
    for _ in range(t):
        x = step(x)
    return x


def valuation(n):
    assert n > 0
    return (n & -n).bit_length()-1


def odd_step(n):
    assert n > 0 and n % 2
    v = 3*n+1
    a = valuation(v)
    return v >> a, a


def directed_trace(z, branches):
    """The signed intercept b keeps the known and unknown arms in fixed order."""
    assert z > 0 and z % 3 == 2
    x, y = z, 9*z+2
    t = p = q = 0
    low_factor, high_factor, b = 1, 9, 2
    x1, y1 = step(x), step(y)
    if z % 2:
        assert x1 % 9 == 8 and y1 == 9*x1-1
    else:
        assert x1 % 3 == 1 and y1 == 9*x1+1
    x2, y2 = step(x1), step(y1)
    arg, residue, modulus, slope, offset = [
        (x2, 2, 3, 27, 2), (x2, 2, 9, 3, -1),
        (x2, 4, 9, 27, -1), (x2, 26, 27, 3, -2),
    ][2*(z % 2) + x1 % 2]
    assert arg % modulus == residue and y2 == slope*x2+offset
    while x != 1:
        e, f = x % 2, y % 2
        branches[e, f] += 1
        assert f == (e+b) % 2
        low_factor *= 3**e
        high_factor *= 3**f
        numerator = 3**(e+f)*b + low_factor*f - high_factor*e
        assert numerator % 2 == 0
        b = numerator//2
        x, y = step(x), step(y)
        p, q, t = p+e, q+f, t+1
        assert x % 3 and y % 3
        assert low_factor*y == high_factor*x+b
    assert 3**p*y == 3**(q+2)+b
    return t, y


def aligned_terminal(w, d):
    """Test the identical-odd-count clock bound on a fixed pair w, 3**d*w."""
    x, y = w, 3**d*w
    a = b = j = largest_previous_lead = 0
    largest_ratio = Fraction(3**d)
    smallest_ratio = Fraction(3**d)
    while x != 1:
        diff = b-a
        dyadic = Fraction(1 << max(diff, 0), 1 << max(-diff, 0))
        old_norm = dyadic*y/x
        old_x = x
        largest_previous_lead = max(largest_previous_lead, diff)
        smallest_ratio = min(smallest_ratio, dyadic)
        largest_ratio = max(largest_ratio, dyadic)
        x, low_twos = odd_step(x)
        y, high_twos = odd_step(y)
        a, b, j = a+low_twos, b+high_twos, j+1
        diff = b-a
        norm = Fraction(1 << max(diff, 0), 1 << max(-diff, 0))*y/x
        assert norm == (3*old_x*old_norm+dyadic)/(3*old_x+1)
        assert smallest_ratio <= norm <= largest_ratio
    diff = b-a
    def cutoff(bits):
        exp = diff+bits
        return exp >= largest_previous_lead and 3**d <= (1 << exp)
    within_base = cutoff(17)
    forced_one = j >= 1 and cutoff(2)
    if within_base:
        assert y <= 2**17
    if forced_one:
        assert y == 1
    return within_base, forced_one, y


def fixed_power_checks():
    for k in range(1, 513):
        x, y = 3**(k-1), 3**k
        l, h, c = 1, 3, 0
        for _ in range(64):
            e, f = x % 2, y % 2
            assert l*y == h*x+c and f == (e+c) % 2
            l, h = 3**e*l, 3**f*h
            value = 3**(e+f)*c+l*f-h*e
            assert value % 2 == 0
            c, x, y = value//2, step(x), step(y)
        assert l*y == h*x+c
    assert endpoint(27, 64) == endpoint(9, 7) == 20
    assert (endpoint(28, 5),endpoint(27, 5)) == (26,71)
    assert (endpoint(28, 6),endpoint(27, 6)) == (13,107)
    for r in range(128):
        x = 13787+(1 << 14)*r
        assert endpoint(x,14) == endpoint(x+1,14) == 614 + 3**6*r


def terminal_family():
    for j in range(1, 33):
        a = 6*j+2
        w = (2**a-1)//3
        z = 2*w
        assert w % 6 == 1
        assert endpoint(z,a) == 2 and endpoint(z,a+1) == 1
        assert endpoint(9*z+2,a+1) == 3**a-1
    for j in range(32):
        e = 103+162*j
        w = 59+128*((2**e-38)//81)
        assert w % 6 == 1
        assert endpoint(w,7) == endpoint(3*w,7) == 2**e
    for j in range(1,33):
        a = 6*j+2
        w = (2**a-1)//3
        assert endpoint(9*(8*w)+2,a+3) == 3**(a-1)-1
        assert endpoint(9*(32*w)+2,a+5) == 3**(4*j+3)-7


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run standard Python so the arithmetic checks are enabled.")
    branches = Counter()
    small, root, max_state = 0, 0, (0,0,0)
    zs = range(2, 100001, 3)
    for z in zs:
        m, y = directed_trace(z, branches)
        small += y <= 2**17
        root += y == 1
        max_state = max(max_state, (y,z,m))
    print(f"Directed starts: {len(zs)}; terminal at 1: {root}; terminal <=2^17: {small}")
    print("Synchronous parity pairs:", sorted(branches.items()))
    print("Largest terminal (state, start, lower clock):", max_state)
    total = small = root = 0
    for w in range(1, 2001, 6):
        for d in range(1, 9):
            passes, forced, _ = aligned_terminal(w,d)
            total += 1
            small += passes
            root += forced
    print(f"Odd-clock cofactor pairs: {total}; certified by 2^17: {small}; forced to 1: {root}")
    fixed_power_checks()
    terminal_family()
    print("Fixed power paths and both one-parameter trajectory checks passed.")

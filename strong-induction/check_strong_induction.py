"""Exact trajectory checks for the finite-cutoff Collatz induction."""


def advance(x, steps):
    for _ in range(steps):
        x = (3*x+1)//2 if x % 2 else x//2
    return x


def split_twos(x):
    exponent = (x & -x).bit_length()-1
    return exponent, x >> exponent


def test_sources(bound):
    easy_runs = 0
    raw_remaining = 0
    after_filter = 0
    removed = 0
    for n in range(2, bound+1):
        if n % 2 == 0 or n % 4 == 1 or n % 3 == 2 or n % 9 == 4:
            continue
        a, u = split_twos(n+1)
        k = a-1
        assert k >= 1 and u % 2 and u % 3
        half = (n-1)//2
        common_factor = 3**k * u
        z, branch = divmod(common_factor, 4)
        assert half == 2**k*u-1
        if branch == 3:
            assert advance(half,k+2) == advance(n,k+3) == 3*z+2
            easy_runs += 1
            continue
        assert branch == 1 and z % 3 == 2
        assert advance(half,k+2) == z and advance(n,k+3) == 9*z+2
        raw_remaining += 1
        ell, w = split_twos(z)
        covered = False
        if ell % 2:
            s = (ell-1)//2
            partner = 3**(s+1)*w
            assert advance(9*z+2,1+2*s) == 3*partner+1
            covered = 3**(k+s) <= 3*2**k*4**s
        elif ell:
            s = (ell-2)//2
            partner = 2*3**(s+2)*w+1
            assert advance(9*z+2,1+2*s) == partner
            covered = 3**(k+s) <= 2**k*4**s
        if covered:
            assert 0 < partner < n
            removed += 1
        else:
            after_filter += 1
    return easy_runs, raw_remaining, removed, after_filter


def powers_of_two(count):
    examples = []
    for s in range(count):
        z = 2*4**s
        u = 4*z+1
        k = 0
        while u % 3 == 0:
            u //= 3
            k += 1
        n = 2**(k+1)*u-1
        m = 3**(s+1)
        assert 3**(k+s) <= 3*2**k*4**s
        assert m < n and advance(n,k+4+2*s) == 3*m+1
        if s < 4:
            examples.append((z,n,m))
    return examples


def second_induction():
    for t in range(64):
        r = 8+64*t
        x = 7*3**(2*r-1)
        assert x % 512 == 237
        assert advance(x,9) == advance(9*x,9) == 81*((x-237)//512)+38
    for x, expected in [(21,(6,1)), (189,(68,38))]:
        time = odd = 0
        y = x
        while y != 1:
            odd += y % 2
            y = advance(y,1)
            time += 1
        assert (time,odd) == expected


if __name__ == "__main__":
    counts = test_sources(100000)
    print("Through 100000: easy odd-run branch, remaining before filter, removed by filter, still requiring a test:", counts)
    print("First four (z, original start, smaller power of three):", powers_of_two(200))
    second_induction()
    print("All path and independent exponent checks passed.")

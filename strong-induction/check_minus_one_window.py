"""Exact replay for the shorter-witness interval and its finite-clock obstruction."""

SEEDS = ((0, 0, 0), (1, 2, 0), (3, 6, 1), (6, 17, 6),
         (77, 348, 170), (115, 470, 223))


def step(n):
    return (3*n+1) >> 1 if n & 1 else n >> 1


def run(n, clock):
    odds = 0
    for _ in range(clock):
        odds += n & 1
        n = step(n)
    return n, odds


def first(n, target, limit):
    odds = 0
    for clock in range(limit+1):
        if n == target:
            return clock, odds
        odds += n & 1
        n = step(n)
    raise AssertionError(("target missed", target, limit))


def seed_table():
    table = {}
    for h, a, q in SEEDS:
        assert first(2-(3 << h), -1, a) == (a, q)
        eta = 2 if h % 2 else 4
        selector = (h+eta+1-(a-q)) % 6
        assert selector not in table
        table[selector] = h, a, q
    assert set(table) == set(range(6))
    return table


def check_window():
    table = seed_table()
    for v in range(1, 98, 6):
        ell = {1: 0, 4: 2, 7: 4}[v%9]
        tv = first(v, 1, 1000)[0]
        for k in (248, 249, 252, 260, 300):
            x = 3**k*v
            z = v << (2*k-1)
            assert first(z, 1, 2*k-1+tv)[0] == 2*k-1+tv
            assert run(9*z+2, 2*k)[0] == step(x)
            for m in range(224, 2*k-247):
                h, a, q = table[(m+ell)%6]
                n = m+(a-q)-1
                u, rem = divmod((v << n)-(1 << h), 3)
                assert rem == 0 and u%3 == 2 and n >= a
                assert run(u, n)[0] == v and first(u, 1, n+tv)[0] == n+tv
                assert run(9*u+2, n) == (3**m*v-1, m-1)
                assert 2*k-1-n == 2*k-m-(a-q) >= 2
            if x%16 == 3:
                assert run(x, 4) == run(x-1, 4) == ((9*x+5)//16, 2)
    k, v, n, h = 252, 19, 262, 6
    z = v << (2*k-1)
    u = ((v << n)-(1 << h))//3
    assert first(z, 1, 517)[0] == 517 and first(u, 1, 276)[0] == 276
    assert table[249%6] == (115, 470, 223)
    assert 2*249-249-(470-223) == 2
    times = [(k, first(3**k, 1, 1720)[0]) for k in range(1, 248, 4)]
    assert len(times) == 62 and max(times, key=lambda t: t[1]) == (221, 1720)
    assert sum(t for _,t in times) == 57627


def check_meetings():
    assert run(27, 64) == (20, 40) and run(3**15-1, 64) == (20, 28)
    assert first(3**135, 1, 902)[0] == 902
    assert first(3**151, 1, 1143)[0] == 1143
    assert pow(3, 1 << 62, 1 << 64) == 1
    assert pow(3, 135, 1024) == 651 and pow(3, 256, 1024) == 1
    assert run(651, 10) == (155, 5) and run(9*651-1, 10) == (155, 3)
    for z in range(30):
        x = 651+(z << 10)
        assert run(x, 10)[0] == run(9*x-1, 10)[0] == 155+243*z
    assert pow(3, 151, 1024) == 587
    assert run(587, 10) == run(586, 10) == (47, 4)


def shadow_residue(horizon, v=1):
    assert v%16 == 1 and horizon >= 4
    k = 3
    for h in range(4, horizon):
        if (v*pow(3, k, 1 << (h+1))+5) % (1 << (h+1)):
            k += 1 << (h-2)
    assert k%4 == 3 and (v*pow(3, k, 1 << horizon)+5)%(1 << horizon) == 0
    return k


def path(n, length):
    values = [n]
    for _ in range(length):
        n = step(n)
        values.append(n)
    return values


def check_obstruction():
    for h in range(4, 129):
        k = shadow_residue(h)
        if h == 64:
            assert k == 2556611305511861515
    # For small windows check *independent* clocks and all nearby exponents.
    # More distant m are excluded either by the two size bounds or by the
    # leading-term rigidity in the proof. No trajectory test is unbounded.
    for v in (1, 49):
        for h in range(4, 17):
            k = shadow_residue(h, v)
            while k < max(2*h, 248):
                k += 1 << (h-2)
            higher = set(path(3**k*v, h))
            for m in range(max(0, k-h-3), k+h+4):
                assert higher.isdisjoint(path(3**m*v-1, h))
    for c in (5, 7, 10):
        assert step(-c) in (-5, -7, -10)
        if c%2:
            assert 7*(3*c-1) <= 20*c
    for c in range(7, 10000, 2):
        assert 7*(3*c-1) >= 20*c


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check the certificates.")
    check_window()
    check_meetings()
    check_obstruction()
    print("Verified six signed first hits and every allowable m at five k for 17 cofactors.")
    print("Verified 62 small powers, the rank-276 example, and the 64- and 10-step meetings.")
    print("Checked the shadow residues for H=4..128 and independent-clock windows for H=4..16.")

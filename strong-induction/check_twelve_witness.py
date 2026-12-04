"""Exact replay for the shorter witness at every k = 32t + 12."""


def shortcut(n):
    return (3*n+1) >> 1 if n & 1 else n >> 1


def trace(n, steps):
    count = 0
    for _ in range(steps):
        count += n & 1
        n = shortcut(n)
    return n, count


def word(n, steps):
    letters = []
    for _ in range(steps):
        letters.append("O" if n & 1 else "E")
        n = shortcut(n)
    return "".join(letters)


def check_identities():
    assert pow(3, 32, 128) == 1
    rows = [(113, "OEOEEEE", 8, 2, 7), (97, "OEOEOOO", 188, 5, 493),
            (123, "OOEOOEO", 236, 5, 319)]
    for r, letters, end, q, offset in rows:
        assert word(r, 7) == letters and trace(r, 7) == (end, q)
        assert (end << 7) - 3**q*r == offset
    assert trace(-94, 10) == (-7, 4) and trace(-7, 3) == (-7, 2)
    assert trace(930, 10) == (74, 4)
    assert trace(20, 5) == (2, 1) and trace(1, 5) == (2, 3)
    for t in range(129):
        k, L = 32*t+12, 48*t+19
        z = 1 << (2*k-1)
        u = ((1 << L)-32)//3
        x = 3**(k-3)-2
        c = (3**(k+2)+7)//128
        assert u % 3 == z % 3 == 2 and 0 < u and (2*k-1)-L == 16*t+4
        assert trace(u, L) == (1, 1) and trace(u, L-1)[0] == 2
        assert trace(3**k, 7) == (c, 2)
        assert trace(x, 7) == (c, 5)
        assert trace(3**(k-1), 7) == (9*c+2, 5)
        target = 3**(k-1)-7
        assert trace(9*u+2, L) == (target, k-2)
        assert trace(target, 5)[0] == trace(x, 5)[0] == (3**k-17)//32
        assert trace(9*u+2, L+7) == (c, k+1)
        assert trace(9*z+2, 2*k+6) == (c, k)
    print("Replayed t=0..128, including both upper clocks and the shorter lower path.")


def earlier_orbits(k):
    """Exact index and first-hit data for all earlier powers, in increasing order."""
    entries = {1: (0, 0, 0)}
    terminal = [(0, 0)]
    for j in range(1, k):
        x, t, q = 3**j, 0, 0
        new = []
        while x not in entries and t < 20000:
            new.append((x, t, q))
            q += x & 1
            x = shortcut(x)
            t += 1
        assert x in entries
        old, b, p = entries[x]
        tau, odds = terminal[old]
        terminal.append((t+tau-b, q+odds-p))
        for state, a, count in new:
            entries[state] = (j, a, count)
    return entries, terminal


def first_contact(x, library):
    a = p = 0
    while x not in library and a < 20000:
        p += x & 1
        x = shortcut(x)
        a += 1
    assert x in library
    return a, p, x, library[x]


def record_example():
    k = 780
    earlier, terminal = earlier_orbits(k)
    # Finite upper limit followed by exact membership. No high score is used.
    high = first_contact(3**k, earlier)
    companion = first_contact(3**(k-3)-2, earlier)
    assert high == (6287, 3191, 119, (19, 47, 15))
    assert companion == (6287, 3194, 119, (19, 47, 15))
    assert trace(3**k, 6284)[0] == 317 and trace(3**19, 46)[0] == 79
    assert 317 == 4*79+1
    a, p, _, (j, b, q) = high
    tau_low, odds_low = terminal[j]
    tau, odds = a+tau_low-b, p+odds_low-q
    score = 2*k+2*odds-tau
    prior = [2*i+2*v-s for i, (s, v) in enumerate(terminal)]
    assert (tau, odds, score, max(prior), score-max(prior)) == (6310,3201,1652,1562,90)
    assert prior[19] == 18 and prior[779] == 1562 and score-prior[19] == 1634
    assert trace(3**780, 6304) == (20, 3200)
    assert trace(3**779, 5960) == (20, 2984)
    L = 1171
    u = ((1 << L)-32)//3
    assert trace(9*u+2, L+tau) == (1, 3980)
    print("k=780: first contact 119 at (6287,47) with j=19; pair gain 1634, record gain 90.")
    print("The shorter witness has length 1171 instead of 1559; upper clocks (1178,1566).")


def power_only_test():
    h = 15
    mod = 1 << h
    assert pow(3, 32*256, mod) == 1
    classes = []
    for t in range(256):
        r = pow(3, 32*t+9, mod)
        if trace(r-2, h) == trace(r, h):
            classes.append((t, r, *trace(r, h)))
    assert classes == [(165, 5731, 128, 6)]
    assert trace(3**9-2, h)[0] != trace(3**9, h)[0]
    print("At clock 15 with j=k-3: exactly t=165 modulo 256 passes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificates.")
    check_identities()
    power_only_test()
    record_example()

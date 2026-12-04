"""Independent exact-integer replay of the directed-transfer identities."""


def step(n):
    return (3*n + 1)//2 if n % 2 else n//2


def endpoint(n, steps):
    for _ in range(steps):
        n = step(n)
    return n


def first_meeting(z, limit):
    x, y = z, 9*z + 2
    for t in range(limit + 1):
        if x == y:
            return t, x
        x, y = step(x), step(y)
    return None


def valuation_family(depths):
    examples = []
    for j in range(depths):
        t = 12*j + 6
        modulus = 1 << t
        residue = (2 + modulus//2)*pow(55, -1, modulus) % modulus
        z0 = residue + modulus*((2 - residue)*pow(modulus, -1, 3) % 3)
        for z in (z0, z0 + 3*modulus, z0 + 3*(j + 2)*modulus):
            assert z % 3 == 2 and (55*z - 2) % modulus == modulus//2
            result = first_meeting(z, t)
            assert result is not None and result[0] == t
        if j < 3:
            examples.append((z0, t, endpoint(z0, t)))
    return examples


def reverse_levels(last):
    # These are all starts visiting 1 at each exact clock, including revisits.
    level = {1}
    checked = 0
    for t in range(1, last + 1):
        level = {2*x for x in level} | {(2*x-1)//3 for x in level if x % 3 == 2}
        if t < 3:
            continue
        for z in level:
            upper = endpoint(9*z + 2, t)
            assert upper < 3**(t+1)
            assert (upper + 1 == 3**(t+1)) == (3*z + 1 == 2**t)
            checked += 1
    return checked


def check_extremal(inputs):
    for j in range(inputs):
        t = 6*j + 4
        z = (2**t - 1)//3
        assert z % 3 == 2
        assert endpoint(z, t-1) == 2 and endpoint(z, t) == 1
        y = 9*z + 2
        for _ in range(t):
            assert y % 2 == 1
            y = step(y)
        assert y == 3**(t+1) - 1


if __name__ == "__main__":
    print("First three (admissible input, first meeting time, meeting point):",
          valuation_family(100))
    print("Reverse-tree witnesses checked through clock 30:", reverse_levels(30))
    check_extremal(100)
    print("Both exact families passed at 100 depths.")

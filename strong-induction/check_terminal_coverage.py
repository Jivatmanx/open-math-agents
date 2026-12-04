"""Reachable Collatz terminals. Standard Python, exact integer arithmetic."""

from collections import deque
from math import gcd


def shortcut(x):
    return (3*x + 1)//2 if x % 2 else x//2


def orbit(x, steps):
    for _ in range(steps):
        x = shortcut(x)
    return x


def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def finite_coverage(depth, bound):
    """Prune below the certified base. Count the remaining eligible inputs."""
    stack = [(1, 0)]
    visited = pruned = explicit = longest = 0
    example = None
    while stack:
        x, level = stack.pop()
        visited += 1
        remaining = depth - level
        if 9*(x << remaining) + 2 < bound:
            pruned += 1
            continue
        y = 9*x + 2
        if x % 3 == 2 and y >= bound:
            explicit += 1
            steps = 0
            while y >= bound and steps < 2000:
                y = shortcut(y)
                steps += 1
            assert y < bound, (x, level)
            if steps > longest:
                longest, example = steps, (x, level)
        if remaining:
            stack.append((2*x, level + 1))
            if x % 3 == 2 and x != 2:
                stack.append(((2*x - 1)//3, level + 1))
    return visited, pruned, explicit, longest, example


def inverse_word(bits, r, binary_places):
    """Unique residue giving these parities and the prescribed endpoint bits."""
    for bit in reversed(bits):
        binary_places += 1
        modulus = 1 << binary_places
        r = ((2*r - 1)*pow(3, -1, modulus) if bit else 2*r) % modulus
    return r


def residue_path(start, goal, modulus):
    """Shortest directed path under either affine branch on an odd modulus."""
    back = {start: None}
    queue = deque([start])
    half = (modulus + 1)//2
    while queue and goal not in back:
        x = queue.popleft()
        for bit, y in enumerate((x*half % modulus, (3*x + 1)*half % modulus)):
            if y not in back:
                back[y] = x, bit
                queue.append(y)
    bits = []
    while goal != start:
        goal, bit = back[goal]
        bits.append(bit)
    return bits[::-1]


def modular_witness(modulus, residue):
    """Return (j,m) for z=16**j * (2**m-1)/3. Replay the terminal mod M."""
    assert modulus > 0 and (modulus % 3 or residue % 3)
    a = v2(modulus)
    odd_modulus = modulus >> a
    d, g = odd_modulus, 0
    while d % 3 == 0:
        d //= 3
        g += 1
    period = 1
    while pow(9, period, d) != 1 % d:
        period += 1
    prefix = 3 + v2(period)
    m = prefix + 2*odd_modulus
    m += (4 - m) % 6
    w = ((1 << m) - 1)//3
    first_j = period*(g + 1)
    start = (w*pow(9, first_j + 1, odd_modulus << prefix) + 2) % (odd_modulus << prefix)
    bits = []
    for _ in range(prefix):
        bits.append(start % 2)
        start = shortcut(start)
    hub = (-1) % odd_modulus
    inward = residue_path(start % odd_modulus, hub, odd_modulus)
    outward = residue_path(hub, residue % odd_modulus, odd_modulus)
    wait = m - prefix - len(inward) - len(outward)
    assert wait >= 0
    bits.extend(inward + [1]*wait + outward)
    assert len(bits) == m
    binary_modulus = 1 << (m + a)
    desired = inverse_word(bits, residue % (1 << a), a)
    current = w*pow(9, first_j + 1, binary_modulus) % binary_modulus
    multiplier = pow(9, period, binary_modulus)
    n = 0
    for i in range(m + a - prefix):
        if ((current + 2) ^ desired) & (1 << (prefix + i)):
            current = current*multiplier % binary_modulus
            n += 1 << i
        multiplier = multiplier*multiplier % binary_modulus
    j = first_j + period*n
    assert (current + 2) % binary_modulus == desired
    replay_modulus = modulus << m
    state = (w*pow(9, j + 1, replay_modulus) + 2) % replay_modulus
    for bit in bits:
        assert state % 2 == bit
        state = shortcut(state)
    assert state % modulus == residue % modulus
    return j, m


def fixed_family():
    def terminal(j):
        return (3645*81**j + 227)//16
    for j in range(40):
        z = 5 << (8*j)
        m = 8*j + 4
        x = z
        for _ in range(m):
            assert x != 1
            x = shortcut(x)
        assert x == 1 and orbit(9*z + 2, m) == terminal(j)
    for h in range(1, 17):
        value, seen = 242, set()
        for _ in range(1 << h):
            assert value % (1 << h) not in seen
            seen.add(value % (1 << h))
            value = (81*value - 1135) % (1 << h)
        assert value == 242 % (1 << h)
    for residue, lower_residue, common in ((214, 9944, 443), (1023, 10416, 155)):
        assert orbit(lower_residue, 14) == orbit(27*lower_residue + 26, 14) == common
        assert pow(729, 2048, 1 << 14) == 1
        for cycle in range(3):
            j = residue + 2048*cycle
            a = 6*j + 2
            x = 3**a - 1
            assert x % (1 << 14) == lower_residue
            assert orbit(x, 14) == orbit(27*x + 26, 14)


def crosscheck_small_tree():
    """Count the exceptions by unpruned inverse levels on small instances."""
    level = {1}
    count = 0
    bound = 257
    for depth in range(24):
        for x in level:
            if x % 3 == 2 and 9*x + 2 >= bound:
                count += 1
                assert orbit(x, depth) == 1
        assert finite_coverage(depth, bound)[2] == count
        level = {2*x for x in level} | {
            (2*x - 1)//3 for x in level if x % 3 == 2 and x != 2
        }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Arithmetic assertions must be enabled.")
    crosscheck_small_tree()
    fixed_family()
    count = 0
    for modulus in range(1, 101):
        for residue in range(modulus):
            if gcd(modulus, 3) == 1 or residue % 3:
                modular_witness(modulus, residue)
                count += 1
    print(f"Replayed {count} modular witnesses for every admissible class through modulus 100.")
    print("Checked first-hit formula for j=0..39 and permutation periods through 2^16.")
    print("Depth 80, exclusive base 2^71:", finite_coverage(80, 1 << 71))

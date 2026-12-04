"""Decide the eventual clock residues for D consecutive starts and g shared odd steps.

The finite search reads a common affine numerator in binary, least significant
digit first. It has no word-length cutoff. Its size grows with D and g.
"""

from collections import deque
import sys


def eventual_residues(width, grade):
    if width < 1 or grade < 1:
        raise ValueError("Specify a positive width and a positive odd-step count.")
    modulus = 3**grade
    weights = [0] + [3**s for s in range(grade)]
    rows = tuple((-modulus * j, grade) for j in range(width))
    start = (rows, 0, 1 % modulus)
    queue = deque([(start, 0, 0)])
    seen = {start}
    answers = {}
    while queue:
        (rows, residue, place), bits, length = queue.popleft()
        if all(carry == 0 and left == 0 for carry, left in rows):
            answers.setdefault(residue, (bits, length))
            # With no marks remaining a nonzero high input cannot be accepted.
            continue
        for digit in (0, 1):
            next_rows = []
            for carry, left in rows:
                total = digit + carry
                mark = total % 2
                if mark and left == 0:
                    break
                next_rows.append(((total - mark * weights[left]) // 2, left - mark))
            else:
                nxt = (tuple(next_rows), (residue + digit * place) % modulus, 2 * place % modulus)
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, bits + (digit << length), length + 1))
    return answers, len(seen)


def decode(value, grade):
    if value < 0:
        return None
    positions = []
    bit = 0
    while value:
        if value % 2:
            if grade == 0 or value < 3 ** (grade - 1):
                return None
            value -= 3 ** (grade - 1)
            grade -= 1
            positions.append(bit)
        value //= 2
        bit += 1
    return positions if grade == 0 else None


def run(width, grade):
    answers, states = eventual_residues(width, grade)
    mod = 3**grade
    for residue, (anchor, _) in answers.items():
        assert anchor % mod == residue
        assert all(decode(anchor - mod * j, grade) is not None for j in range(width))
    print(f"Width {width}, odd steps {grade}, modulus {mod}, reachable states {states}")
    print("Accepted residues:", sorted(answers))
    return answers


if __name__ == "__main__":
    if len(sys.argv) == 3:
        run(*map(int, sys.argv[1:]))
    elif len(sys.argv) == 1:
        assert not run(5, 2)
        assert set(run(5, 3)) == {8}
        assert not run(6, 3)
        assert set(run(5, 4)) == {r for r in range(81) if r % 3}
    else:
        raise SystemExit("Usage: python first_hit_spectrum.py [WIDTH ODD_STEPS]")

"""Audit the attached words without importing or executing their verifier."""

import argparse
import ast
import re
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path


def read_rows(path):
    if path.is_dir():
        leaf = re.compile(r'-- row (\d+) (\d+) ([DHIOC]+)\n(.*?)(?=\n(?:-- row |(?:private )?theorem |end ))',re.S)
        rows = []
        for part in sorted(path.glob("Part*.lean")):
            for r,m,word,term in leaf.findall(part.read_text(encoding="utf-8")):
                demand(word=="".join(re.findall(r'"([DHIOC]+)"',term)),
                       "Lean segments do not spell the row")
                rows.append((int(m),int(r),word))
        demand(rows, "no certificate leaves in directory")
        return rows
    tree = ast.parse(path.read_text(encoding="utf-8-sig"))
    assignment, = [stmt for stmt in tree.body if isinstance(stmt, ast.Assign)
                   and any(isinstance(name, ast.Name) and name.id == "ROWS"
                           for name in stmt.targets)]
    return [(m, r, word) for m, word, reps in ast.literal_eval(assignment.value)
            for r in reps]


def demand(test, message):
    if not test:
        raise ValueError(message)


def replay_back(n, word):
    path = [n]
    for op in reversed(word):
        y = path[-1]
        if op == "D":
            demand(y % 2 == 0, "double has no integer parent")
            x = y // 2
        elif op == "H":
            x = 2*y
        elif op == "O":
            demand(y % 3 == 2, "no odd parent")
            x = (2*y-1)//3
        elif op == "I":
            demand(y % 2 == 1, "endpoint of inverse odd step is even")
            x = (3*y+1)//2
        elif op == "C":
            demand(y % 36 == 21, "unlicensed forward tripling")
            x = y//3
        else:
            raise ValueError(op)
        path.append(x)
    return path[::-1]


def cover(m, r, rows):
    """Prove exhaustiveness by splitting disjoint progressions into 2 or 3 children."""
    if len(rows) == 1:
        stride, first, _ = rows[0]
        demand((stride, first % m) == (m, r), "incomplete residue leaf")
        return 1
    factor = gcd(*(stride//m for stride, _, _ in rows))
    split = next((f for f in (2, 3) if factor % f == 0), None)
    demand(split is not None, "no common split of the alleged partition")
    total = 0
    for digit in range(split):
        new_m = split*m
        new_r = r+digit*m
        subset = [row for row in rows if row[1] % new_m == new_r]
        demand(subset, "uncovered residue")
        total += cover(new_m, new_r, subset)
    return total


def audit(rows):
    count = trips = 0
    price, height = Fraction(0), Fraction(1)
    for m, r, word in rows:
        demand(2 <= r <= m+1, "wrong initial representative")
        base = replay_back(r, word)
        other = replay_back(r+m, word)
        slope = [v-u for u,v in zip(base, other)]
        demand(0 < base[0] < r and 0 < slope[0] <= m, "source descent")
        for i, (value, delta) in enumerate(zip(base,slope)):
            demand(min(value, delta)>0, "nonpositive vertex or increment")
            ratio = max(Fraction(value,r), Fraction(delta,m))
            height = max(height,ratio)
            if i < len(word) and word[i] == "C":
                demand(value % 12 == 7 and delta % 12 == 0, "cofactor class")
                price = max(price,ratio)
                trips += 1
        count += len(word)
    demand(price <= 128 and height <= 4096, "numerical budget")
    leaves = cover(1,0,rows)
    demand(leaves == len(rows), "unvisited rows")
    print(f"{leaves} progression leaves; period {lcm(*(m for m,_,_ in rows))}")
    print(f"{count} edges; {trips} forward triplings; cofactor {price}; height {height}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    audit(read_rows(parser.parse_args().certificate))

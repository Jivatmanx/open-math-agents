"""Exact replay of the supplementary routes, with a CRT check of their coverage."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import re

from check_cutoff_64 import Row, local_guard, replay_back, require


def audit(path):
    source = path.read_text(encoding="utf-8")
    imports = re.findall(r"^import (CollatzBand\.Part\d+)$",source,re.M)
    require(len(imports)==16 and len(set(imports))==16,"unexpected bank modules")
    rows = []
    for module in imports:
        part = (path.parent/Path(*module.split("."))).with_suffix(".lean").read_text(encoding="utf-8")
        rows.extend(Row(int(m),int(r),word) for m,r,word in
                    re.findall(r'⟨(\d+),\s*(\d+),\s*"([DHOIC]+)"⟩',part))
    tail = source.split("def gaps :",1)[1]
    gap_text = tail.split("]", 1)[0]
    gaps = [(int(m), int(r)) for m, r in re.findall(r'\((\d+),\s*(\d+)\)', gap_text)]
    for row in rows:
        m, r, word = row.stride, row.rep, row.word
        first = replay_back(r, word)
        next_ = replay_back(r+m, word)
        slopes = [z-x for x,z in zip(first, next_)]
        for states, target in ((first, r), (slopes, m)):
            require(all(0<x<=1024*target for x in states), ("height", row))
            require(3*29089*states[0]<=64*511*target, ("source charge", row))
            for i, op in enumerate(word):
                if op == "C":
                    require(3*states[i]<=64*target, ("tripling charge", row, i))
        for i, op in enumerate(word):
            require(all(local_guard(op, v[i], v[i+1]) for v in (first,next_)),
                    ("edge guard", row, i))
    bins = [(row.stride, row.rep) for row in rows]+gaps
    for m,r in bins:
        require(m%3==0 and r%3==2 and 4096<=r<4096+m, ("representative",m,r))
    for (m,r),(n,s) in combinations(bins,2):
        require((r-s)%gcd(m,n)!=0, ("overlap",m,r,n,s))
    period = lcm(*(m for m,r in bins))
    covered = sum(period//row.stride for row in rows)
    uncovered = sum(period//m for m,r in gaps)
    require(covered+uncovered==period//3, "incomplete partition")
    return dict(rows=len(rows), gaps=len(gaps), moves=sum(len(row.word) for row in rows),
                longest=max(len(row.word) for row in rows), period=period,
                covered=covered, uncovered=uncovered,
                proportion=Fraction(covered,period//3))


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path,nargs="?",default=Path(__file__).with_name("CollatzNextBandRows.lean"))
    for key,value in audit(parser.parse_args().file).items():
        print(f"{key}: {value}")

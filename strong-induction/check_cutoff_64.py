"""Independent audit of crossing_cutoff_64.py. Only the literal SPECIAL data
are read from the attachment. Pass --original to compare the earlier rows.
The default replay reads the equivalent literal data from the Lean file.
"""
import argparse
import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re


BASE = 432
PERIOD = 7776
EXPECTED_SHA = "6e4a51af3cf719ecf17f4eaedc4c5c57a59bb4d65781f724f26377337e8410bf"


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Row:
    stride: int
    rep: int
    word: str


def load_rows(path):
    if path.suffix == ".py":
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == EXPECTED_SHA, "unexpected certificate hash")
        assigns = [ast.literal_eval(n.value) for n in ast.parse(raw).body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "SPECIAL" for t in n.targets)]
        require(len(assigns) == 1, "expected one literal SPECIAL table")
        special = [Row(m,r,w) for m,reps,w in assigns[0] for r in reps]
    else:
        section = path.read_text(encoding="utf-8").split("def specialGroup :",1)[1].split("def group ",1)[0]
        special = [Row(int(m),int(r),w) for m,r,w in re.findall(r'⟨(\d+),\s*(\d+),\s*"([DHOIC]+)"⟩',section)]
    rows = []
    for r in range(2, BASE+2):
        word = "D" if r%2 == 0 else "DI" if r%4 == 1 else "O" if r%3 == 2 else ""
        if word:
            rows.append(Row(BASE,r,word))
    return rows + special


def prior_words(path):
    text = path.read_text(encoding="utf-8").split("private def listed",1)[1].split("def word",1)[0]
    listed = {}
    for rr,word in re.findall(r'^  \| ([\d |]+) => "([DHOIC]+)"$',text,re.M):
        listed.update((int(r),word) for r in rr.split("|"))
    return {r: ("D" if r%2 == 0 else "DI" if r%4 == 1 else "O" if r%3 == 2 else listed[r])
            for r in range(2,BASE+2)}


def shortcut(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def replay_back(target, word):
    """Recover every state by inverting the individual equations at an integer."""
    end = target
    states = [end]
    for op in reversed(word):
        if op == "D":
            require(end%2 == 0, ("D",end))
            start = end//2
        elif op == "H":
            start = 2*end
        elif op == "O":
            require(end%3 == 2, ("O",end))
            start = (2*end-1)//3
        elif op == "I":
            require(end%2 == 1, ("I",end))
            start = (3*end+1)//2
        elif op == "C":
            require(end%3 == 0, ("C",end))
            start = end//3
        else:
            raise ValueError(op)
        states.append(start)
        end = start
    return list(reversed(states))


def local_guard(op, x, z):
    if op == "D":
        return z == 2*x and shortcut(z) == x
    if op == "H":
        return x%2 == 0 and z == shortcut(x)
    if op == "O":
        return x%2 == 1 and 2*z == 3*x+1
    if op == "I":
        return x%3 == 2 and z%2 == 1 and 3*z+1 == 2*x
    return op == "C" and x%6 == 1 and z == 3*x


def audit(rows, original=None):
    require(len(rows) == 442, "wrong row count")
    owner = [None]*PERIOD
    for idx,row in enumerate(rows):
        require(2 <= row.rep < row.stride+2 and PERIOD%row.stride == 0, row)
        for k in range(row.rep-2, PERIOD, row.stride):
            require(owner[k] is None, ("overlap",k+2))
            owner[k] = idx
    require(all(i is not None for i in owner), "partition has a gap")
    removed = {}
    if original:
        old = prior_words(original)
        for r,w in old.items():
            sub = [x for x in rows if (x.rep-2)%BASE+2 == r]
            if sub != [Row(BASE,r,w)]:
                removed[r] = len(sub)
        require(removed == {15:3,79:5,123:2,159:1,231:3,267:1,295:2,375:1}, removed)
    worst_c = (Fraction(0),)
    worst_v = (Fraction(0),)
    moves = charges = charged_rows = 0
    for row in rows:
        m,r,word = row.stride,row.rep,row.word
        a = replay_back(r, word)
        b = replay_back(r+m, word)
        diff = [v-u for u,v in zip(a,b)]
        require(0<a[0]<r and 0<diff[0]<=m, ("source",row))
        require(a[-1]==r and diff[-1]==m, ("target",row))
        for i,(v,d) in enumerate(zip(a,diff)):
            require(v>0 and d>0 and v<=1024*r and d<=1024*m, ("height",row,i))
            worst_v = max(worst_v, (Fraction(v,r),r,m,i,0,v),
                           (Fraction(d,m),r,m,i,1,d))
        for i,op in enumerate(word):
            require(local_guard(op,a[i],a[i+1]) and local_guard(op,b[i],b[i+1]), ("guard",row,i))
            if op == "C":
                require(a[i]%6==1 and diff[i]%6==0, ("licence",row,i))
                require(a[i]<=64*r and diff[i]<=64*m, ("charge",row,i))
                worst_c = max(worst_c, (Fraction(a[i],r),r,m,i+1,0,a[i]),
                               (Fraction(diff[i],m),r,m,i+1,1,diff[i]))
                charges += 1
        moves += len(word)
        charged_rows += "C" in word
    require(worst_c[0]==Fraction(29089,511), worst_c)
    return dict(rows=len(rows), strides=dict(sorted(Counter(x.stride for x in rows).items())),
                partition=len(owner), moves=moves, triplings=charges, charged_rows=charged_rows,
                longest=max(len(x.word) for x in rows), replacements=removed,
                peak_cofactor=worst_c, peak_vertex=worst_v)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path,nargs="?",default=Path(__file__).with_name("CollatzCutoff64.lean"))
    parser.add_argument("--original",type=Path)
    args = parser.parse_args()
    for k,v in audit(load_rows(args.file), args.original).items():
        print(f"{k}: {v}")

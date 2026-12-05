"""Exact Collatz visitors and a forward search starting at a supplied crossing.

python check_run_visitors.py --audit
python check_run_visitors.py --H 2 --state 7688 --steps 0
The state is supplied by the caller. No score-crossing assumption is needed
for a positive certificate, and an exhausted window only excludes that prefix.
"""
import argparse
from dataclasses import asdict, dataclass
from functools import cache
import json


def step(n):
    return (3*n + 1)//2 if n & 1 else n//2


def v3unit(n):
    l = 0
    while n % 3 == 0:
        n //= 3
        l += 1
    return l, n


def v2(n):
    return (n & -n).bit_length() - 1


def iterate(n, steps):
    odds = 0
    for _ in range(steps):
        odds += n & 1
        n = step(n)
    return n, odds


@dataclass(frozen=True)
class Visitor:
    d: int
    ell: int
    u: int
    b: int
    licence: str


def candidates(e, y, ternary_ceiling=None):
    if e < 2 or e & 1 or y < 1:
        raise ValueError("expected even e >= 2 and positive y")
    S = 1 << e
    q = (S - 1)//3
    if ternary_ceiling is None:
        ternary_ceiling = 3**e
    end = ((ternary_ceiling - 2)//y).bit_length()
    for d in range(end):
        ell, u = v3unit((y << d) + 1)
        charge = u << ell
        if not ell or charge % 9 != 4 or charge >= S:
            continue
        b = (charge - 1)//3
        if 128*u < q:
            licence = "core below cutoff"
        elif 128*b < q:
            licence = "cofactor below cutoff"
        else:
            licence = "additional lower convergence proof needed"
        yield Visitor(d, ell, u, b, licence)


def ordinary_ancestors(y):
    """Every smaller ordinary ancestor W for a single odd-run / halving word."""
    for d in range(y.bit_length()):
        ell, u = v3unit((y << d) + 1)
        if ell:
            w = (u << ell) - 1
            if w < y:
                yield w, ell+d


def descending_chain(q, y):
    """Exhaust the strictly decreasing ordinary inverse paths.

    Return a certified cutoff root and its exact forward distance to y, or
    None if this proof class is empty. No tripling licence is presumed.
    """
    stack = [(y, 0)]
    seen = {y}
    while stack:
        x, elapsed = stack.pop()
        if 128*x < q:
            return x, elapsed
        for w, distance in ordinary_ancestors(x):
            if w not in seen:
                seen.add(w)
                stack.append((w, elapsed+distance))
    return None


@cache
def parity_blocks(width):
    rows = []
    for r in range(1 << width):
        end, odds = iterate(r,width)
        rows.append((3**odds,end))
    return rows


def first_root(x, limit=None):
    # Call only when the current proof already establishes G(x).
    t = 0
    width = 14
    rows = parity_blocks(width)
    size = len(rows)
    while x >= size and (limit is None or t+width <= limit):
        # No intermediate clock before width can reach 1, since T(n) >= n/2.
        slope, off = rows[x & (size-1)]
        x = slope*(x >> width) + off
        t += width
    while x != 1:
        if limit is not None and t >= limit:
            raise AssertionError("known-source replay deadline exhausted")
        x = step(x)
        t += 1
    return t


def parity_deadline(q, y):
    """A sufficient elapsed deadline determined by actual low binary digits."""
    R = (q+127)//128
    if y < R:
        return 0
    if R < 7:
        return None
    m = (y//R).bit_length()
    n = 21*m
    p = iterate(y % (1 << n),n)[1]
    return n if p <= 12*m else None


def elapsed_search(e, y, length, inverse=False):
    """All times returned here are measured from y, the supplied checkpoint."""
    q = (2**e - 1)//3
    ternary_ceiling = 3**e
    for h in range(length+1):
        if 128*y < q or y == 1:
            return {"elapsed": h, "state": y, "certificate": "direct cutoff" if 128*y < q else "one"}
        for v in candidates(e, y, ternary_ceiling):
            if v.licence != "additional lower convergence proof needed":
                return {"elapsed": h, "state": y, "visitor": asdict(v)}
        if inverse:
            root = descending_chain(q, y)
            if root:
                w, distance = root
                assert 128*w < q and iterate(w, distance)[0] == y
                tau = first_root(w)
                # A visit to the cycle may be later than the first hit of the root.
                remaining = tau-distance if tau >= distance else int(y != 1)
                return {"elapsed": h, "state": y, "cutoff_ancestor": w,
                        "ancestor_clock": distance, "deadline_from_checkpoint": h+remaining}
        y = step(y)
    return {"tested_through": length, "result": "no certificate in the tested window"}


def delayed_start(H):
    if H < 3:
        raise ValueError("delayed-start construction requires H >= 3")
    e = 2 + 2*3**H
    m = H + 3
    J = e - (3**m-1).bit_length() - 6
    if (J+m) % 6 == 2:
        J -= 1
    return e, m, J, (3**m << J)-1


def narrow_start(H):
    """The general narrow-band construction; H >= 3 also fits these replays."""
    if H < 3:
        raise ValueError("narrow-start construction requires H >= 3")
    e = 2 + 2*3**H
    q = (2**e-1)//3
    m, J = H+3, e-2*H-22
    D = (3**m) << J
    s = 2 if pow(2, J+m, 9) == 4 else 1
    v = 9*(q//(1152*D)+1)+s
    return e, m, J, v, D*v-1


def audit():
    # An independent census follows the actual parities from every proper b.
    total_y = total_words = 0
    for e in range(2, 13, 2):
        q = (2**e-1)//3
        expected = {}
        for b in range(1, q, 6):
            x = 3*b
            ell = 0
            while x & 1:
                x = step(x)
                ell += 1
                expected.setdefault(x, set()).add((b, ell, 0))
            d = 0
            while x % 2 == 0:
                x //= 2
                d += 1
                expected.setdefault(x, set()).add((b, ell, d))
        for y in range(1, 3**e):
            got = {(v.b,v.ell,v.d) for v in candidates(e,y)}
            assert got == expected.get(y,set()), (e,y,got)
            total_words += len(got)
        total_y += 3**e-1
        assert all(y < 3**e for y in expected)
    print(f"Complete forward/reverse census: {total_y} states, {total_words} words; even e=2..12.")

    assert list(candidates(20,7688)) == [Visitor(2,3,1139,3037,"core below cutoff")]
    assert iterate(3037,3) == (1139,1) and iterate(9111,5) == (7688,3)
    assert iterate((9**10-1)//8,57)[0] == 7688
    print("H=2, y=7688: unique proper word OOOEE, b=3037, u=1139, q=349525.")
    for y in range(2731, 12001):
        n = parity_deadline(349525,y)
        if n is not None:
            z = y
            for _ in range(n+1):
                if 128*z < 349525:
                    break
                z = step(z)
            else:
                raise AssertionError(("missed parity deadline",y,n))

    meetings = rigid = pure = 0
    for e in range(4, 17, 2):
        raw = 3**e-1
        q = (2**e-1)//3
        high = {}
        x = raw
        p = 0
        for a in range(2*e + 25):
            high.setdefault(x,[]).append((a,p))
            p += x & 1
            x = step(x)
        for b in range(1,q,6):
            n = 3*b
            m = v2(n+1)
            for t in range(2*e + 25):
                for a, p in high.get(n,()):
                    r = min(t,m)
                    s = t-r
                    L = max(a,s)
                    v = iterate(iterate(3*b,r)[0],s)[1]
                    first = 3*b+1 == 2**r and a == s and e+p == r+v
                    if first:
                        assert r % 2 == 0 and r//2 < e//2
                        rigid += 1
                    else:
                        assert min(e+p,r+v)<L
                        assert 3**(e+p+1) < 2**(e+1)*3**L
                    if r and v == 0:
                        assert s < a and 3**r < 3**p * 2**(a-p)
                        pure += 1
                    meetings += 1
                n = step(n)
    print(f"Clock census: {meetings} actual meetings, {rigid} rigid, {pure} pure-run; "
          "even e=4..16, a,t <= 2e+24.")
    b = (2**50-1)//3
    assert b%6 == 1 and b < (2**56-1)//3 and v2(3*b+1) == 50
    assert iterate(3**56-1,32) == (799466813982583695245,8)
    assert iterate(3*b,82) == (799466813982583695245,64)
    assert iterate(3**50-1,32) == (799466813982583695245,14)
    print("Rigid witness e=56, r=50, a=s=32; both adjusted odd counts are 64.")

    for H in (3,4,5):
        e,m,J,y = delayed_start(H)
        q = (2**e-1)//3
        root = 2**(J+m)-1
        assert 128*y >= q and 128*root < q and iterate(root,m)[0] == y
        z = y
        for time in range(J+1):
            assert 128*z >= q and not list(candidates(e,z)), (H,time)
            z = step(z)
        result = elapsed_search(e,y,first_root(root)-m)
        assert result["elapsed"] > J
        assert elapsed_search(e,y,0,inverse=True)["deadline_from_checkpoint"] >= result["elapsed"]
        print(f"H={H}: constructed checkpoint, J={J}, first cutoff-licensed stop at +{result['elapsed']}, "
              f"ordinary-root deadline +{first_root(root)-m}.")
    for H in (3, 4, 5):
        e,m,J,v,y = narrow_start(H)
        q = (2**e-1)//3
        root = (v << (J+m))-1
        assert 120*y < q <= 128*y and 128*root < q and iterate(root,m)[0] == y
        z = y
        for _ in range(J+1):
            assert 128*z >= q and not list(candidates(e,z))
            z = step(z)
        deadline = first_root(root)-m
        result = elapsed_search(e,y,deadline)
        assert result["elapsed"] > J
        print(f"Narrow band H={H}: J={J}, v={v}, first cutoff-licensed stop +{result['elapsed']}, "
              f"deadline +{deadline}.")
    e,m,J,v,y = narrow_start(11)
    q = (2**e-1)//3
    w = (v << (J+m))-1
    assert (J,m,v) == (354252,14,9587)
    assert 128*y >= q > 120*y and 128*w < q and iterate(w,m)[0] == y
    assert first_root(w, 3064551)-m == 3064537
    print("Narrow band H=11: J=354252, cutoff-ancestor first-hit deadline +3064537.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--H", type=int)
    parser.add_argument("--state", type=int)
    parser.add_argument("--steps", type=int, default=0)
    parser.add_argument("--candidates", action="store_true",
                        help="list every proper odd-run visitor at the supplied state")
    parser.add_argument("--parity", action="store_true",
                        help="extend the elapsed prefix to a proved local parity deadline if available")
    parser.add_argument("--inverse", action="store_true",
                        help="also exhaust decreasing ordinary ancestors down to the cutoff")
    args = parser.parse_args()
    if args.audit:
        audit()
    elif args.H is not None and args.H >= 0 and args.state is not None and args.state > 0 and args.steps >= 0:
        e = 2+2*3**args.H
        if args.candidates:
            result = {"state": args.state, "candidates": [asdict(v) for v in candidates(e,args.state)]}
        else:
            n = parity_deadline((2**e-1)//3,args.state) if args.parity else None
            result = elapsed_search(e,args.state,max(args.steps,n or 0),args.inverse)
            if args.parity:
                result["parity_deadline_from_checkpoint"] = n
        def printable(v):
            if isinstance(v, dict):
                return {k: printable(n) for k,n in v.items()}
            if isinstance(v, list):
                return [printable(n) for n in v]
            return hex(v) if isinstance(v,int) and v.bit_length()>160 else v
        print(json.dumps(printable(result),indent=2))
    else:
        parser.error("supply --audit or --H, --state and a nonnegative --steps")

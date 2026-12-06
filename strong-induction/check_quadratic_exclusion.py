"""Exhaust all balanced gaps d>=5 at the supplied clock. From the same directory
as unit32_h90.py and check_quadratic_mersenne.py, run e.g.
    python check_quadratic_exclusion.py 57 1957 1958 3259
    python check_quadratic_exclusion.py 99769 4194304 8388608
COLLATZ_GMP can name an installed GMP library. An optional power(bits,e)
callback to exhaustive may accelerate 9^e modulo 2^bits at long clocks.

At any prefix, D=8*C-3^p depends only on its parity word. Extending the
prefix can only increase D/3^p, since each new odd position adds a positive
term. Also D>=7*3^p-8*2^p. The target's final D and p set the upper gap
bound. Within each group, two source representatives with the same landing
and adjusted count stay together for every compatible lift. One suffices
for the remainder. Rejections by prefix inequalities apply to the whole
group. At the last clock all remaining groups are checked against the target.
"""
from argparse import ArgumentParser
from ctypes import c_ulong, sizeof
from functools import lru_cache
from time import monotonic

from check_quadratic_mersenne import exponent, replay
from unit32_h90 import advance, arith


NATIVE_MAX = (1 << (8*sizeof(c_ulong)))-1


def three(k):
    return arith.three(k) if k<=NATIVE_MAX else 3**k


def profile(x, t):
    if t<=NATIVE_MAX:
        return advance(x,t)
    return replay(x,t,arith.mul,three)


@lru_cache(maxsize=24)
def mask(bits):
    return (1 << bits) - 1


def intercept(x, y, odds, steps):
    return (y << (steps + 3)) - arith.mul(three(odds), 8*x + 1)


def default_power(bits, e):
    if arith.lib:
        return arith.calc('powm',(9,e,1 << bits))
    return pow(9,e,1 << bits)


def exhaustive(H, t, power=default_power):
    residue = power(t+3,exponent(H,0,t))
    R = (residue-1)//8
    end, p = profile(R, t)
    total = intercept(R, end, p, t)
    ordinary_bound = (t-p)//2
    if ordinary_bound.bit_length() > H:
        ordinary_bound = min(3**H, ordinary_bound)
    lo, hi = -1, ordinary_bound+1
    while hi-lo > 1:
        d = (lo+hi)//2
        j = p + 2*d
        if 7*three(j) - (8 << j) <= total:
            lo = d
        else:
            hi = d
    print('H', H, 'clock', t, 'target odds', p, 'parity bound', ordinary_bound,
          'intercept bound', lo, 'target intercept bits', total.bit_length(), flush=True)
    if lo < 5:
        return None
    base_power = power(t+3,exponent(H,lo,t))
    if (arith.mul(three(2*lo),base_power) & mask(t+3)) != residue:
        raise ArithmeticError('inconsistent common representative')
    base = (base_power-1)//8

    def at(d,s):
        delta = lo-d
        factor = three(2*delta) if 3*delta <= s else pow(9, delta, 1 << (s+3))
        return (arith.mul(base & mask(s), factor) + (factor-1)//8) & mask(s)

    pool = list(range(lo, 4, -1)) + [0]
    start = monotonic()
    s = 36
    while True:
        s = min(s,t)
        keep = []
        i = 0
        while i < len(pool):
            head = pool[i]
            stop = head-max(32,s//4)
            x = at(head,s)
            prev = head
            bank = {}
            while i < len(pool) and pool[i] >= stop:
                d = pool[i]
                if d != prev:
                    step = three(2*(prev-d))
                    x = arith.mul(x,step) + (step-1)//8
                prev = d
                y,j = profile(x,s)
                key = (y,j+2*(head-d))
                if key in bank:
                    if d == 0:
                        return s, bank[key]
                else:
                    bank[key] = d
                    possible = s-j <= t-p-2*d and (s<t or j == p+2*d)
                    remaining_power = p+2*d-j
                    if d and possible and remaining_power >= 0 and s<t:
                        partial = intercept(x,y,j,s)
                        # The exact inequality follows from 2**1584962 < 3**1000000.
                        if partial>0 and (total<=0 or partial.bit_length()-1
                              + 1584962*remaining_power//1000000 >= total.bit_length()):
                            possible = False
                    if d==0 or possible:
                        keep.append(d)
                i += 1
        pool = keep
        print('prefix',s,'representatives',len(pool)-1,'sec',round(monotonic()-start,2),flush=True)
        if pool == [0] or s == t:
            break
        s *= 4
    for d in pool:
        if d == 0:
            continue
        x = at(d,t)
        y,j = profile(x,t)
        if j == p+2*d and intercept(x,y,j,t)==total:
            return t,d
    return None


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('H',type=int)
    parser.add_argument('clock',type=int,nargs='+')
    args = parser.parse_args()
    if args.H%64 != 57 or min(args.clock)<1:
        parser.error('requires H=57 mod 64 and positive clocks')
    assert 3**1000000 > 1 << 1584962
    for t in args.clock:
        print('result',args.H,t,exhaustive(args.H,t),flush=True)

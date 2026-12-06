"""Exact close-gap certificates for X_j=(9^j-1)/8, K=3^H+1.

The paired starts at precision t are common integer representatives for all
the selected arms. Equal endpoints and the adjusted odd counts certify actual
equality. Absence at the last clock excludes every earlier balanced contact
for that gap. The original deadline counts only gaps at least five.

Use --benchmark to reproduce the three least residues, first meeting clocks
and odd counts. Use --small to check all finite bases of the gap-one theorem.
Use --bank mersenne_close_gap_results.json for the close-gap survey. Each pair
in gaps is [tested_clock, met_by_that_clock]. A positive field supplies a
witness at the stated clock and a negative one excludes the entire prefix.
The optional original_witness field is [clock,gap] for a separate d>=5 hit.
The first entries are [first_clock,target_odds,visitor_odds]. The check uses
opposite penultimate parities as well as equal landings and adjusted counts.
The all_gaps_through field records the preceding all-gap exclusion program's
full horizon. Add --exhaustion to replay it. --max-clock restricts the audit
to recorded checkpoints at or below that bound. Long clocks can also be
checked by passing a fast modular-power function and an exact affine iterator
to replay_file(). The input to a replay is a binary residue. At high precision
the survey evaluated the same integer power by FLINT's 2-adic exponential
and logarithm and used a second affine iterator for the independent audit.

Uniform arithmetic
------------------
For H>=2, m=h-4=16 mod 18 and 2^m=7 mod 27. Thus a=(2^m-1)/3 is
11 mod 18, b=(2a-1)/3 is 7 mod 12 and 0<b<q. The two lower shortcuts
b -> a -> 2^(m-1) establish G(b). The strict prior at b now gives G(3b).
The first two upper steps are 3b -> 2*M_(m-1) -> M_(m-1). The adjacent
odd and even Mersennes reach X_(K-2) at clocks m+2 and m+3 respectively.
This puts the upper arm at X_(K-2) at raw clock h. The target 3q=M_h
reaches X_K at clock h+3. At the benchmark the 158-step meeting therefore
uses raw clocks h+161 and h+158. For each gap d the slopes agree when
9^d*3^p=3^(p+2d). The binary valuation of the change in X_K when H,H'
have fixed parity is 2+v2(H-H'). Thus a 158-digit witness lifts to the
H residue modulo 2^156; the first gap-one hit at 117 lifts modulo 2^115.

For gap one, write M_(h-2)=3^(H+1)*U. For H>=1, U=7 mod 9 by cubing
the identity for H, starting with (4^3-1)/9=7. Take w=2^(H+1)*U-1.
Its first H+1 odd departures give M_(h-2)-1=2*M_(h-3). A halving then
reaches M_(h-3). Its h-step ordinary path gives X_(K-1). Starting instead
from M_(h-2) takes h+1 steps to the same state. Since q=4*3^H*U+1 and
64*2^H<=3^H for H>=11, w>0 and 128*w<q. The original bounded_cutoff
supplies G(w) by strong induction on the positive target n<=w. Each row
starts at a smaller source. Its triplings are taken forward at already
reached v with v<=128*n<q. Their antecedents follow along the row.

At H=0,...,5 the finite target X_(K-1) reaches 1 directly. At H=6,...,10
it meets X_(K-1-g) at the gaps and clocks in check_small_H(). Those earlier
arms are all rooted from the uniform gap-two source. From G(M_(2j+2)),
its adjacent odd Mersenne M_(2j+1) is good. For j>=1 it is 7 mod 12 and
strictly below q in the descending tower. Licensing its triple then gives
T^3(3*M_(2j+1))=T^2(M_(2j)). This roots the next even index, two lower.
The Lean proofs are CollatzMersenneCloseSource.lean and CollatzMersenneClose.lean.
"""
import argparse
import json
from pathlib import Path

try:
    from check_quadratic_mersenne import exponent, power_nine, replay
except ModuleNotFoundError as error:
    if error.name!='check_quadratic_mersenne':
        raise

    def exponent(H, d, clock):
        return (pow(3,H,1 << clock)+1-d) % (1 << clock)

    def power_nine(bits, exp):
        return pow(9,exp,1 << bits)

    def replay(x, t):
        odds=0
        for _ in range(t):
            odds+=x%2
            x=step(x)
        return x,odds


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def states(H, gaps, clock, power=power_nine):
    largest = max(gaps)
    require(H>=0 and min(gaps)>=1 and clock>=1, 'invalid exponent, gap or clock')
    require(largest.bit_length() <= H or largest <= 3**H, 'gap beyond K-1')
    low = (power(clock+3,exponent(H,largest,clock))-1)//8
    bank = {largest: low}
    for d in range(largest-1,-1,-1):
        low = 9*low+1
        if d==0 or d in gaps:
            bank[d] = low
    return bank


def at_clock(H, gaps, clock, power=power_nine, advance=replay):
    bank = states(H,gaps,clock,power)
    y, p = advance(bank[0],clock)
    hits = {}
    for d in gaps:
        end, odds = advance(bank[d],clock)
        if end==y and odds==p+2*d:
            hits[d] = (p,odds)
    return hits


def first_clock(H, d, limit, power=power_nine):
    """Literal independent one-step replay; convenient for short witnesses."""
    bank = states(H,(d,),limit,power)
    x, y = bank[0], bank[d]
    px = py = 0
    for t in range(limit+1):
        if x==y and py==px+2*d:
            return t,px,py,x
        px += x%2
        py += y%2
        x, y = step(x), step(y)
    return None


def split_first(x, y, d, limit, advance=replay):
    """Earliest balanced clock from two common representatives with a known hit."""
    p = o = used = 0
    remaining = limit
    while remaining>128:
        part = remaining//2
        high, ph = advance(x,part)
        low, pl = advance(y,part)
        if high==low and o+pl==p+ph+2*d:
            remaining = part
        else:
            x,y = high,low
            p,o = p+ph,o+pl
            used += part
            remaining -= part
    for i in range(remaining+1):
        if x==y and o==p+2*d:
            return used+i,p,o
        p+=x%2
        o+=y%2
        x,y=step(x),step(y)
    raise ArithmeticError('supplied positive bound has no balanced hit')


def audit_first(lower, d, first, advance=replay):
    f, upper_count, lower_count = first
    require(f>0 and lower_count==upper_count+2*d,'first-contact grade')
    lower &= (1 << f)-1
    upper = 9**d*lower+(9**d-1)//8
    x,p = advance(upper,f-1)
    y,o = advance(lower,f-1)
    require(x%2!=y%2 and step(x)==step(y),'first-contact parents')
    require(upper_count==p+x%2 and lower_count==o+y%2,'first-contact odd counts')


def audit_from_target(H, gaps, t, power=power_nine, advance=replay, three=None, first=None):
    """Independent audit. Recover each earlier least residue by modular division
    by nine, then restore the target's omitted carry at the final clock.
    """
    if three is None:
        three=lambda p: 3**p
    modulus = 1 << (t+3)
    P = power(t+3,exponent(H,0,t))
    require(0<P<modulus and P%8==1, 'target residue')
    target = (P-1)//8
    landing, count = advance(target,t)
    coefficient = three(count)
    inverse = pow(modulus % 9,-1,9)
    earlier_power = P
    result = {}
    for d in range(1,max(gaps)+1):
        extra = (-(earlier_power%9)*inverse)%9
        earlier_power, remainder = divmod(earlier_power+extra*modulus,9)
        require(not remainder and earlier_power%8==1, 'earlier residue')
        if d in gaps:
            carry, remainder = divmod(9**d*earlier_power-P,modulus)
            require(not remainder, 'inexact carry')
            low, odds = advance((earlier_power-1)//8,t)
            result[d] = odds==count+2*d and low==landing+coefficient*carry
            if first and str(d) in first:
                require(first[str(d)][0]<=t and result[d],'invalid first-hit bound')
                audit_first((earlier_power-1)//8,d,first[str(d)],advance)
    return result


def check_small_H():
    for H, clock in enumerate((0,59,124,487,1140,3828)):
        x = (9**(3**H)-1)//8
        for _ in range(clock):
            require(x!=1, 'earlier first hit')
            x = step(x)
        require(x==1, 'direct small first hit')
        print('small H, first hit from X_(K-1)',H,clock)
    for H,g,clock in ((6,2,125),(7,1,101),(8,4,168),(9,14,352),(10,3,43)):
        k=3**H
        x,y=(9**k-1)//8,(9**(k-g)-1)//8
        require(0<k-g<=k-1,'source is not in the rooted lower tower')
        px=py=0
        for _ in range(clock):
            px+=x%2
            py+=y%2
            x,y=step(x),step(y)
        require(x==y and py==px+2*g,'small normalized meeting')
        print('small H, index gap below K-1, clock, counts',H,g,clock,px,py)


def benchmark():
    H=99769
    for d,t,hi,lo in ((1,117,59,61),(2,158,76,80),(3,158,76,82)):
        actual=first_clock(H,d,t)
        require(actual is not None and actual[:3]==(t,hi,lo),'benchmark first contact')
        require(audit_from_target(H,(d,),t)=={d:True},'independent benchmark audit')
        require(audit_from_target(H,(d,),t-1)=={d:False},'penultimate clock')
        print('gap, clock, least earlier residue, representative endpoint, counts',
              d,t,states(H,(d,),t)[d],actual[3],hi,lo)


def replay_file(path, max_clock=None, power=power_nine, advance=replay, three=None):
    data = json.loads(Path(path).read_text(encoding='utf8'))
    previous = 0
    checks = []
    for row in data:
        H = row['H']
        require(H>previous, 'exponents out of order')
        previous = H
        groups = {}
        for gap, result in row['gaps'].items():
            t, expected = result
            if max_clock is None or t<=max_clock:
                groups.setdefault(t,{})[int(gap)] = expected
        if 'original_witness' in row:
            t,d=row['original_witness']
            require(d>=5,'original witness gap')
            if max_clock is None or t<=max_clock:
                groups.setdefault(t,{})[d]=True
        first=row.get('first',{})
        if first:
            positives={d for d,(_,ok) in row['gaps'].items() if ok}
            if 'original_witness' in row:
                positives.add(str(row['original_witness'][1]))
            require(set(first)==positives,'incomplete first-hit record')
        checks.extend((t,H,expected,first) for t,expected in groups.items())
    for t,H,expected,first in sorted(checks):
        observed = audit_from_target(H,tuple(expected),t,power,advance,three,first)
        require(observed==expected, f'wrong outcome at {H}, {t}')
    return len(data),sum(len(expected) for _,_,expected,_ in checks)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--H',type=int,default=99769)
    p.add_argument('--clock',type=int,default=158)
    p.add_argument('--gaps',nargs='+',type=int,default=[1,2,3])
    p.add_argument('--bank',type=Path)
    p.add_argument('--max-clock',type=int)
    p.add_argument('--exhaustion',action='store_true')
    p.add_argument('--small',action='store_true')
    p.add_argument('--benchmark',action='store_true')
    args = p.parse_args()
    if args.bank:
        print('rows and individual gap checks',replay_file(args.bank,args.max_clock))
        if args.exhaustion:
            from check_quadratic_exclusion import exhaustive
            for row in json.loads(args.bank.read_text(encoding='utf8')):
                t=row.get('all_gaps_through')
                if t is not None and (args.max_clock is None or t<=args.max_clock):
                    require(all(row['gaps'][str(d)]==[t,False] for d in range(1,5)),
                            'close-gap exclusion does not reach this horizon')
                    require(exhaustive(row['H'],t) is None,'found a qualifying larger gap')
    elif args.small:
        check_small_H()
    elif args.benchmark:
        benchmark()
    else:
        print('at supplied clock',at_clock(args.H,tuple(args.gaps),args.clock))
        for d in args.gaps:
            print('first clock, target odds, visitor odds, representative endpoint',
                  d, first_clock(args.H,d,args.clock))


if __name__=='__main__':
    main()

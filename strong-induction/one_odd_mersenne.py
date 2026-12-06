"""Two stopping tests for the normalized smaller antecedent.

Put h=2+2*3^H, m=(h+4)/3, q=(2^h-1)/3, X_j=(9^j-1)/8 and U=X_m-2.
The proposed deadline 2h is verified here for H=3,...,1200 and for
specified infinite classes. Its universal validity remains open.

Checking a catalogue meeting

For offset f=0 or 2 take r=(X_j-f) mod 2^t and let p be its t-step
odd count. The usual binary lift gives

    8*2^t*T^t(X_j-f) = 3^(2j+p) + bias,
    bias = 8*2^t*T^t(r) - 3^p*(8r+1+8f).

Thus a target with index m and offset 2 matches a visitor with index
m+d and offset 0 once their biases agree and p_target=p_visitor+2d.
The two comparisons only depend on m mod 2^t. For t>=4 this residue
is periodic in H with period 2^(t-3). At t=18 the code covers 16612
of 32768 exponent classes. The grade condition forces |d|<=9, which
lies inside the prescribed catalogue for H>=4. The bank of individual
certificates uses the actual admissible indices on each side of m.

An exact initial obstruction for even H

Let D=v2(9^(m+1)-73)-3. Since m=8 mod 16, D>=4. The target U is
congruent modulo 2^D to the rational number -10/9. Here and below a
congruence of rationals with odd denominators has its usual meaning
after clearing those denominators. Its path is EOO to zero followed
by even departures. Hence the actual first three steps are EOO, and

    T^t(U)=(9^(m+1)-73)/2^(t+3)     for 3<=t<=D.

The state at D is odd. If the cutoff has not been reached by D, no
catalogue member can meet with both clocks <=D. In fact, with U_D
at least q/128, h=3m-4 gives

    2^D <= 48*9^(m+1)/(2^h-1) < 13824*(9/8)^m.

Since (9/8)^5<2 and m>=56, D<m/5+14 and m>=2D+3.

For the clock comparison, suppose a,b<=D and T^a(U)=T^b(X_k).
The elementary inequalities x/2 <= T(x) <= 2x imply
9^k >= (9^m-17)/4^D > 9^(m-D). Write each affine word as
2^a*T^a(x)=3^p*x+C, with 0<=C<=3^a-2^a. After clearing both
denominators in the meeting we obtain

    |2^b*3^(2m+p)-2^a*3^(2k+p')| < 34*6^D.

The difference is divisible by 9^min(k,m), which is greater than
34*6^D when m>=2D+3. It vanishes, so a=b and p=p'+2(k-m).
This also forces equality of the two affine formulas as functions
of 9^m. Continue the existing meeting to the common clock D.

Now substitute 73/9 for 9^m. Since 9^(m+1)=73 mod 2^(D+3), all
parities through D are preserved on both arms. The target seed is
-10/9 and reaches zero at clock 3. The visitor seed is

    ((73/9)*9^(k-m)-1)/8 > -1/8.

It is nonzero, since 73 is not an integral power of 9. Halving
preserves nonzero values, and any odd departure from this interval
has strictly positive landing. The visitor therefore cannot reach zero.

Unbounded necessary clocks

For any prescribed t>=4 one can solve 9^(m+1)=73 mod 2^(t+3).
The map m -> X_m permutes residues mod 2^t because
v2(9^a-9^b)=3+v2(a-b) when a!=b. The solution m is 8 mod 16.
Powers of 9 run through all residues 1 mod 8, so odd powers of 3
run through all residues 3 mod 8. Thus m=2+2*3^(H-1) realizes the
required m with even H in a full class mod 2^(t-3). Choose H
arbitrarily large in the class. The target exceeds its cutoff through
t because U/2^t grows faster than 2^h/384 for fixed t. The same
clock comparison with t in place of D excludes all catalogue meetings
through t; only congruence modulo 2^t is needed. In particular there
are infinitely many actual H defeating any given constant deadline.
This argument allows the proposed deadline 2h to remain valid.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json


def signature(index,offset,clock):
    # The power depends only on index mod 2**clock, including for negative index.
    scale=1<<clock
    r=((pow(9,index,8*scale)-1)//8-offset) % scale
    y,p=r,0
    for _ in range(clock):
        if y%2:
            p+=1
            y=(3*y+1)//2
        else:
            y//=2
    return p,8*scale*y-3**p*(8*r+1+8*offset)


def census(clock):
    if not 4<=clock<=19:
        raise ValueError("choose a clock in [4,19] for the full census")
    period=1<<(clock-3)
    modulus=8*period
    candidates={}
    # Preserve the actual differences when m straddles the modular boundary.
    for k in range(-clock,modulus+clock):
        p,shift=signature(k,0,clock)
        candidates[2*k+p,shift]=k
    power=1
    hits=Counter()
    for H in range(1,period+1):
        m=(2+2*power)%modulus
        p,shift=signature(m,2,clock)
        k=candidates.get((2*m+p,shift))
        if k is not None:
            hits[k-m]+=1
        power=3*power % modulus
    return sum(hits.values()),period,dict(sorted(hits.items()))


def obstruction_residue(t):
    """Lift an even H with X_m == 8/9 mod 2**t, one bit at a time."""
    if t<4:
        raise ValueError("at least four bits needed")
    H=2
    for bits in range(5,t+1):
        mod=1<<bits
        def test(H):
            m=(2+2*pow(3,H-1,mod))%mod
            return (9*pow(9,m,8*mod)-73)%(8*mod)==0
        if not test(H):
            H+=1<<(bits-4)
        if not test(H):
            raise ArithmeticError("no exponent lift")
    return H % (1<<(t-3)),1<<(t-3)


def direct_cutoff(H):
    """Skip only intervals protected by the deterministic bound T^i(x)>=x/2^i."""
    from unit32_h90 import advance, arith
    h=2+2*3**H
    m=(h+4)//3
    cutoff=(((1<<h)-1)//3-1)//128
    x=(arith.three(2*m)-17)//8
    t=0
    while t<2*h and x>cutoff:
        block=min(2*h-t,max(1,x.bit_length()-cutoff.bit_length()-1))
        x,_=advance(x,block)
        t+=block
    if x>cutoff:
        raise ValueError(f"no direct cutoff by 2h at H={H}")
    arith.three.cache_clear()
    return t


def run():
    parser=ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--clock",type=int,default=16)
    parser.add_argument("--bank",type=Path,help="verify the finite range of recorded (clock, offset) witnesses")
    parser.add_argument("--direct",nargs=2,type=int,metavar=("FIRST","LAST"),
                        help="also replay the first direct cutoff clocks using unit32_h90")
    args=parser.parse_args()
    z,count,gaps=census(args.clock)
    print(f"{z}/{count} H classes = {Fraction(z,count)}; example offsets {gaps}")
    for H,d,t in [(4,1,40),(5,1,5),(22,-1,9)]:
        m=2+2*3**(H-1)
        p,f=signature(m,2,t)
        j,g=signature(m+d,0,t)
        if (p,f)!=(2*d+j,g):
            raise ArithmeticError("invalid balanced identity")
        print(f"H={H}, d={d:+}, clock={t}, odd counts {(p,j)}")
    for t in (8,16,32,64):
        print("anchored H residue and modulus through clock",t,obstruction_residue(t))
    if args.bank:
        pairs=json.loads(args.bank.read_text(encoding="utf-8"))
        for H, (t,d) in enumerate(pairs,4):
            # Reduce the exponent before modular exponentiation. The target
            # index and its admissible range are still checked as integers.
            h=2+2*3**H
            m=(h+4)//3
            if not (0<=t<=2*h and 1<=2*(m+d)<=h-9):
                raise ValueError(f"index or clock out of range at H={H}")
            idx=m%(1<<t)
            p,f=signature(idx,2,t)
            q,g=signature(idx+d,0,t)
            if (p,f)!=(q+2*d,g):
                raise ValueError(f"failed affine identity at H={H}")
        h=56
        q=((1<<h)-1)//3
        x=(9**20-17)//8
        for t in range(59):
            if 128*x<q:break
            x=(3*x+1)//2 if x%2 else x//2
        if t!=58 or 128*x>=q:
            raise ValueError("base H=3 failed")
        print("H=3 first cutoff at 58; individual two-arm proofs for all",
              f"4 <= H <= {3+len(pairs)}; largest clock {max(t for t,_ in pairs)}")
    if args.direct:
        first,last=args.direct
        if first<3 or last<first:
            parser.error("--direct requires 3 <= FIRST <= LAST")
        for H in range(first,last+1):
            print("H and first direct cutoff clock",H,direct_cutoff(H),flush=True)


if __name__=="__main__":
    run()

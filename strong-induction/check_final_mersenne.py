"""Independent replay and stopping tests for the original Mersenne cofactor.

Use the shortcut T, write X_j=(9^j-1)/8, h=2+2*3^H, K=h/2 and q=(2^h-1)/3.
Every positive catalogue certificate produced here uses a gap d>=5, so its
source 2^(h-2d)-1 satisfies 128*source<q. No tripling at or above q is used.

The exact-depth decision

Take H=25 mod 32, T0=ell+5 and P=9^K. At P=-29/3 the signed target
X_K=-4/3 reaches zero and has one odd departure through T0. The earlier
seed at gap d is

    u_d=-(3*9^d+29)/(24*9^d).

It is strictly between -1/3 and zero. For every positive lift of this
exact depth, its value at the exit clock is

    T^T0(X_(K-d))=3^j*z+s,
    s=T^T0(u_d),  j=p_T0(u_d)-2d-1.

Consequently s=1 and j=1 give 3z+1 and a literal meeting at the next
shortcut. This is decidable by checking 5<=d<=floor((ell+3)/2).
Every successful gap satisfies 3^(2d+1)<2^(ell+6)<3^h and hence d<K.
Indeed the first odd departure sends u_d to a number greater than 1/4
(for d>=5). Every later even step halves the value and each odd step
multiplies it by more than 3/2. Apply this at the certified landing 1.

If this finite test is negative, no fixed further clock cap works for
the entire exact depth. To prove it, take the second signed reference
z=-1/3. It has exactly one initial odd departure and lands at zero.
It is realized to arbitrary binary precision by arbitrarily large H in
the required progression. This follows from the valuation formulas

    v2(9^a-9^b)=3+v2(a-b),
    v2(X_K(H)-X_K(H'))=2+v2(H-H')     for distinct same-parity H,H'.

The signed visitor at the exit is now s-3^(j-1). If j>=1 this is an
integer. No nonzero integer reaches zero under the signed shortcut.
If it already equals zero, the extra target odd departure requires
j=1 for adjusted counts to match, so s=1. When j=0, s is a positive
integer and s-1/3 stays positive. For j<0 a positive s has denominator
dividing 3^(-j), so s>=3^j. A negative s means no odd departure has
yet occurred: s=u_d/2^T0. In that case s-3^(j-1) is nonzero and
strictly above -1/3. Its orbit cannot reach zero.

For any fixed cap, cutoff entry and a meeting with Z are excluded on
all sufficiently large lifts by ordinary size bounds. An earlier X
meeting at bounded clocks forces d bounded, since x/2<=T(x)<=2x.
An infinite set of such meetings would fix d, the clocks and both
words on a subsequence. The two affine functions of P would agree
identically. Comparing powers of two forces equal clocks measured
from X_K. Comparing powers of three forces adjusted balance. Evaluating
at the second reference contradicts the signed test above. This proves
the dichotomy even when the two proposed clocks are independent.
It excludes a cap depending only on ell and even one also depending
on v2(z+1), which is 1 on these lifts. It leaves the 4h deadline open.

An explicit cylinder uses n=ell+C+10 and 9^K congruent to
-(2^(ell+8)+87)/9 modulo 2^n. Take h>=12*(C+ell+10). If two normalized
clocks are <=L and h>=3L+8, any ordinary meeting is balanced at equal
clocks: write 8*2^a*T^a(X_k)=3^(2k+p)+B, |B|<=8*3^a. The shared
value is at least X_K/2^L, and
X_K/2^L>5*3^L. Both leading terms exceed 3^(L+3). After clearing to
2^L their difference is divisible by 3^(L+3) but has absolute value at
most 16*3^L. It vanishes. The specified precision covers L=ell+5+C
and an additional step for continuing a meeting at z. This gives a
computable progression of missed tests, at every failed exact ell.

At most one exact ell is contributed by each d: at a visit to 1 the
next departure is odd, so the same odd count cannot recur at 1.
The preceding bound on d gives upper density at most log(2)/(2log(3))
among the depth values for which a fixed post-exit cap is possible.

Density in H

For any fixed d>=5 let a=2d+3 and c=2^(2d)-1. The pair of starts
2^a*x and 2^a*x+c lands after a steps at x and 9^d*x+(9^d-1)/8
with 0 and 2d odd departures. The fixed-shift Haar tail estimate in
Theorem 13.19 of Petojevic and Tamura (arXiv:2611.39424) bounds the
failure probability through n by O_c(1/sqrt(n)). Restricting to that
initial residue multiplies the bound by at most 2^a. Set x=X_(K-d);
its dyadic residues on H=25 mod 32, or any fixed exact ell, fill one
cylinder uniformly at all finer levels. A physical balanced meeting
before the full entrance prefix can be continued to its end; the two
odd counts there differ by 2d, so such early absorption is impossible.
Counting periods and taking n=floor(log2(N)/2) proves O_d(N/sqrt(log N))
possible failures up to H=N for an ordinary meeting with this one
independently certified earlier index by clock ceil(log2 H). The same
argument in a fixed exact-ell stratum has an ell-dependent constant.
The exit itself precedes such a balanced meeting: through the exit
the target's -4/3 shadow reaches zero and every u_d avoids zero.
For any fixed ell the density assertion also holds inside every fixed
further exponent class. It does not certify an individual exceptional H.

In fact the successful depths of the uniform-cap test have density zero.
Give each d its unique label t-5 if it visits 1 with precisely 2d+2 odd
departures, and an empty label otherwise. The signed seeds obey
u_d=9*u_(d+1)+1. The same fixed-shift argument with d=1 in the embedding
(initial shift 3, clocks 5) bounds the Haar probability of failing to
join these two affine arms by clock n by O(1/sqrt(n)). As the integer
index d varies, u_(d+1) permutes the residues modulo 2^n: its differences
have exactly v2(d-d') powers of two by the order of 9. Thus among d<=L
only O(L/sqrt(n)+2^n) adjacent pairs fail this comparison. If d>=n and
the two join, their odd counts differ by two and neither can yet have
attained its prescribed count. Their future labels are identical,
including an empty label. The number of distinct labels is bounded by
one plus the number of changes. Every successful ell<=L has a witness
d<=(L+3)/2. Taking n=floor(log2(L)/2) yields O(L/sqrt(log L)) distinct
successful depths <=L. This counts depths. The preceding density-one
result instead counts the actual exponents within each depth.

Cost of using the other two stops

If the cutoff is entered at clock a from z, halving is the fastest
possible decrease, and 2^a > 9*(3/2)^h / 2^(ell+1). If T^a(z)=T^b(Z)
and L=max(a,b), the inequalities T^a(z)>=z/2^a and
T^b(Z)+1<=(3/2)^b*(Z+1) give

    3^(h+1-2m) < 2^(ell+5)*3^L.

In particular an antecedent visitor requires
L>(h-5)/3-(ell+5)*log(2)/log(3). There is an optional uniform bound on
the depth from Bugeaud, Compositio Math. 132 (2002), Theorem 3, DOI
10.1023/A:1015825809661. In modulus 8, apply the theorem to
9^(h+1)-29^2, whose binary valuation is ell+9. The bases 9 and 841
are 1 modulo 8 and multiplicatively independent. The elementary
specialization in CollatzNumericalPowers.simple_estimate gives
ell+9 < 512*log(29)*log(h+1)^2 for h+1>=2^64. Since log(t)^2/t
decreases above exp(2), this implies ell<h/64 there. The sole smaller
H in 25 mod 32 is H=25, with ell=4, which also satisfies the inequality.
Thus direct cutoff needs more than 9h/16 steps, and meeting Z needs
at least one clock greater than 5h/16, on the entire prescribed AP.
These are lower bounds. The proposed cap of 4h allows both mechanisms.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json
import os


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def step_num(n, den):
    return (3*n+den)//2 if n%2 else n//2


def stats(n,den,t):
    p=0
    for _ in range(t):
        p+=n%2
        n=step_num(n,den)
    return n,p


@lru_cache(maxsize=1)
def blocks12():
    return [(a,3**p,p) for a,p in (stats(x,1,12) for x in range(4096))]


def positive_word(x,t):
    table=blocks12()
    odds=0
    for _ in range(t//12):
        base,slope,n=table[x & 4095]
        x=base+slope*(x>>12)
        odds+=n
    y,n=stats(x,1,t%12)
    return y,odds+n


def power9_mod(exponent,bits):
    if os.environ.get("COLLATZ_GMP") and bits>4096:
        from unit32_h90 import arith
        return arith.calc("powm",(9,exponent,1<<bits))
    mask=(1<<bits)-1
    value=1
    for bit in bin(exponent)[2:]:
        value=value*value & mask
        if bit=="1":value=9*value & mask
    return value


def signed_start(c,d):
    den=9**d
    return -c-(den-1)//8,den


def lift_residue(H,n):
    M=1<<n
    K=(1+pow(3,H,M))%M
    return (pow(9,K,8*M)-1)//8


def valuation(n):
    require(n!=0,"valuation of zero")
    return (n&-n).bit_length()-1


def exponent_for(c,prec):
    """Select one exponent residue, verifying uniqueness at every binary split."""
    roots=[H for H in range(2) if (lift_residue(H,3)+c)%8==0]
    require(len(roots)==1,"inaccessible initial class")
    H=roots[0]
    for bits in range(4,prec+1):
        modulus=1<<(bits-3)
        roots=[a for a in (H,H+modulus) if (lift_residue(a,bits)+c)%(1<<bits)==0]
        require(len(roots)==1,"nonunique exponent bit")
        H=roots[0]
    return H,1<<(prec-2)


def verify_row(c,E,N,H0):
    require(exponent_for(c,N)==(H0,1<<(N-2)),"wrong H progression")
    row=[]
    grades={}
    d=0
    while True:
        n,b=signed_start(c,d)
        if d and 3*n>-b:
            # All larger gaps are even closer, in real value, to -1/8.
            break
        t=p=0
        seen=set()
        while n!=-b and n not in seen and 3*n<=-b:
            require(3*n!=-2*b,"extra-clock shadow")
            seen.add(n)
            p+=n%2;t+=1;n=step_num(n,b)
        if n==-b:
            if d:grades[d]=E-(t-p)-2*d
            if d in (0,8,9):row.append((d,t,p,t-p))
        d+=1
    require(row[0][3]==E and max(r[1] for r in row)==N,"bracket duration")
    require(grades.get(8)==-1 and grades.get(9)==1 and 0 not in grades.values(),"gains")
    # A second exhaustive check uses only the even-departure budget. Either
    # the numerator is fixed or the allowed number of even steps is spent.
    largest=0
    for d in range(1,(E+1)//2+1):
        n,b=signed_start(c,d)
        t=e=0
        while True:
            if t>=N:
                require(not (n==-b and e+2*d==E),"balanced at r")
                require(not (3*n==-2*b and e+2*d==E+1),"balanced at r+1")
                if n==-b or e+2*d>E+1:break
            e+=int(n%2==0);n=step_num(n,b);t+=1
            require(t<=1000,"unverified finite scan")
        largest=max(largest,t)
    print("row",c,"(gap,clock,odd,even)",row,"grades",grades,"budget scan",largest)


def exit_residue(ell):
    # Exact ell fixes 3*9^K+29 = 2^(ell+8) mod 2^(ell+9).
    n=ell+9
    P=(((1<<(ell+8))-29)*pow(3,-1,1<<n))%(1<<n)
    r=(P-1)//8
    return exponent_for(-r,n-3)


def obstruction(ell,cap):
    """Return H residue, period and a sufficient lower bound on h."""
    n=ell+cap+10
    M=1<<n
    P=(-(2**(ell+8)+87)*pow(9,-1,M))%M
    H,period=exponent_for(-((P-1)//8),n-3)
    require(H%32==25,"obstruction outside parent AP")
    require(valuation((3*P+29)%M)==ell+8,"wrong prescribed depth")
    assertable=(3*P+29)//(1<<(ell+8))
    require((3*assertable+1)%(1<<(cap+2))==0,"wrong post-exit pole")
    return H,period,12*(cap+ell+10)


def delayed_second_run(extra):
    """A threshold R0 excluding balanced contacts through R+extra, even after
    the next actual run, for all R=v2(X_K+44)>=R0. Here ell=2 and the
    run starting at z has exact length R-7. The target has only six even
    departures through R. Each visitor at the reference -44 has unbounded
    even count: gap 1 starts at -5, gap 2 at -2/3 and larger ones above
    -1/3. None reaches -1, the only odd-denominator rational that can
    remain odd forever. This loop therefore terminates for each extra.
    """
    require(extra>=0,"negative time cap")
    threshold=8
    for d in range(1,(6+extra)//2+1):
        n,b=signed_start(44,d)
        e=t=0
        while e+2*d<=6+extra:
            e+=int(n%2==0)
            n=step_num(n,b)
            t+=1
        threshold=max(threshold,t)
    return threshold


def normalized_misses(H,t):
    """Exact equal-clock comparison at t, sufficient to exclude all earlier
    balanced clocks since such a meeting persists. Count every possible gap.
    """
    M=1<<(t+3)
    K=(1+pow(3,H,1<<t))%(1<<t)
    r=pow(9,K,M)
    target=(r-1)//8
    end,p=stats(target,1,t)
    maxgap=(t-p)//2
    for d in range(1,maxgap+1):
        a=(r*pow(9,-d,M)%M-1)//8
        b,n=stats(a,1,t)
        if n==p+2*d:
            scale=9**d
            q=(scale*a+(scale-1)//8-target)//(1<<t)
            if b==end+3**p*q:return False,d
    return True,maxgap


def immediate(limit,gap_min=5,gap_max=None):
    """For 2<=ell<=limit, list all immediate universal hits at T(z).

At X_K=-4/3 the earlier X_(K-d) is n/b with b=3*9^d. After T=ell+5
steps this visitor has value s and p odd steps. Its actual exit state is
3^(p-2d-1)*z+s. A witness s=1 and p=2d+2 supplies 3z+1. The scan across
each d uses a denominator which decreases by 3 on odd departures.
"""
    require(limit>=2,"depth range")
    hits={}
    den=3*9**(gap_min-1)
    upper=(limit+3)//2 if gap_max is None else min(gap_max,(limit+3)//2)
    for d in range(gap_min,upper+1):
        den*=9
        n=-(den+29)//8
        require(8*n==-den-29,"initial denominator")
        b=den;p=0
        for t in range(limit+6):
            if p==2*d+2 and n==b:
                if t>=7:hits.setdefault(t-5,[]).append(d)
                break
            if p>2*d+2:break
            if n%2==0:n//=2
            else:
                p+=1
                if b==1:n=(3*n+1)//2
                else:b//=3;n=(n+b)//2
    return hits


def rerun_exit(ell,d):
    T=ell+5
    n,b=-(3*9**d+29)//8,3*9**d
    landing,p=stats(n,b,T)
    require(landing==b and p==2*d+2,"immediate signed witness")
    # Independent replay at two adjacent representatives of the exact stratum.
    mod=1<<(T+4)
    P=((1<<(ell+8))-29)*pow(3,-1,mod)%mod
    U=P*pow(9,-d,mod)%mod
    for a in (U,U+mod):
        x=(9**d*a-1)//8
        lo=(a-1)//8
        z=(3*9**d*a+29)//(1<<(ell+8))
        require(valuation(3*9**d*a+29)==ell+8,"wrong exit")
        require(stats(x,1,T)[0]==z and stats(lo,1,T)[0]==3*z+1,"positive affine replay")
        require(stats(x,1,T+1)[0]==stats(lo,1,T+1)[0],"positive meeting")


def actual_case(H,t,d):
    K=3**H+1
    r=power9_mod((K-d)%(1<<t),t+3)
    low=(r-1)//8
    high=(9**d*r-1)//8
    a,p=positive_word(high,t)
    b,j=positive_word(low,t)
    require(a==b and j==p+2*d,"actual meeting")
    h=2*K
    require(d>=5 and K>d and t<=4*h,"catalogue eligibility or clock")
    k_res=pow(9,K,1<<160)
    ell=valuation((3*k_res+29)%(1<<160))-8
    require(ell>=2 and t>=ell+5 and H%32==25,"parent phase")
    return ell,t-ell-5,t,p,j


def finite_cases(data):
    rows=json.loads(Path(data).read_text(encoding="utf8"))
    for i,(t,d) in enumerate(rows):
        actual_case(25+32*i,t,d)
    print("entire tested H range",25,25+32*(len(rows)-1),"max clock",max(t for t,d in rows))


def run():
    ap=ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--max-ell",type=int,default=1024)
    ap.add_argument("--depth",type=int,help="decide the uniform-cap test for one exact depth")
    ap.add_argument("--cap",type=int,default=40,help="clock cap for a failed-depth counterfamily")
    ap.add_argument("--cases",type=Path)
    args=ap.parse_args()
    if args.depth is not None:
        require(args.depth>=2 and args.cap>=0,"depth or cap out of range")
        matches=immediate(args.depth).get(args.depth,[])
        if matches:
            for d in matches:rerun_exit(args.depth,d)
            print("H class and one-step gaps",exit_residue(args.depth),matches)
        else:
            print("no uniform post-exit cap; for the specified cap use H residue,"
                  " modulus and lower bound on h",obstruction(args.depth,args.cap))
        return
    for row in [(6787109676,35,42,236031769657),(6033972566,36,45,6005022886504)]:
        verify_row(*row)
    require(exponent_for(-84,7)==(25,32),"wrong parent progression")
    for i in range(2,24):
        H,mod=exit_residue(i)
        require(H%32==25 and mod==1<<(i+4),"exact exit class")
    hits=immediate(args.max_ell)
    for ell,ds in hits.items():
        for d in ds:rerun_exit(ell,d)
    print("immediate exact depths",len(hits),"through",args.max_ell,
          "first",sorted(hits.items())[:12],"last",sorted(hits.items())[-2:])
    near=immediate(args.max_ell,1,4)
    for ell,ds in near.items():
        for d in ds:rerun_exit(ell,d)
    print("additional earlier indices with gaps below five",sorted(near.items()))
    print("H=25",(506,14),actual_case(25,506,14))
    missed=obstruction(2,40)
    require(normalized_misses(missed[0],47)[0],"counterfamily at normalized clock 47")
    print("ell=2, cap=40: H residue, period and sufficient h",missed)
    print("thresholds for second-run extra clocks",
          [(c,delayed_second_run(c)) for c in (2,10,40,100)])
    if args.cases:finite_cases(args.cases)


if __name__=="__main__":
    run()

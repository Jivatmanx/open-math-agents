"""Verify balanced contacts for H = 57 mod 64 using ordinary integer arithmetic.

Each [clock, gap] in quadratic_mersenne_meetings.json applies to H=57+64*i
at that array index. A null records an unproved case. The common representative
used in verify() makes the endpoint and the departure-count checks independent.
Run without arguments for the small exhaustive checks. Use --bank and optionally
--max-clock to replay the stored witnesses. Very large clocks benefit from GMP.

Definitions and original prior
------------------------------
Put K=3^H+1, h=2K, q=(2^h-1)/3, X_j=(9^j-1)/8, and T(x)=(3x+1)/2 for odd
x and x/2 for even x. A balanced gap d has equal states at one clock t and
visitor count p_t(X_(K-d))=p_t(X_K)+2d. Every such meeting persists. For
5<=d<K, 128*(2^(h-2d)-1)<q. This Mersenne start is therefore convergent by
the cutoff under the smaller-tripling prior. Its initial h-2d odds and three
halvings lead to X_(K-d). The same ordinary identity connects 3q to X_K.

Depth count in the supplied checker
-----------------------------------
Its u_d=-(3*9^d+29)/(24*9^d) satisfies u_d=9u_(d+1)+1. LTE gives
v2(u_d-u_e)=v2(d-e). The words EEEEE, OOEEE from 32x, 32x+3 land at
x, 9x+1. Theorem 13.19 at shift three bounds failures of balanced coalescence
by O(1/sqrt(b)) in binary Haar measure after b+5 steps. Conditioning the
first start to be 0 modulo 32 costs at most 32. Hence at most O(2^b/sqrt(b))
out of all 2^b residues of x fail the adjacent, adjusted comparison through b.
The isometry in d visits those residues exactly once per complete period.
For depths <=L take b=floor(log2 L); relevant gaps are <=(L+3)/2. A partial
period costs at most the number of failures of a full period. Deleting bad
adjacencies leaves O(L/sqrt(log L)) runs. Within a run the state and adjusted
odd count agree after b. Each individual gap visits 1 with exactly 2d+2 odds
at most once. Every return to 1 uses another odd departure. Thus each run
adds at most one late passing depth, and the early clocks add at most b.
Reference: https://arxiv.org/html/2611.39424v1 (Theorem 13.19).

There is also a count for the prescribed exponent class itself. Fix gap five
and apply the same shift-three estimate to the five adjacent pairs from
X_(K-5) through X_K. On H=57 mod 64, each of the five lower states fills one
residue modulo 256 uniformly at every finer binary precision: its difference
at H,H' has valuation 2+v2(H-H'). Conditioning on this residue costs at most
256. For H in [N,2N), take t=floor(log2 N). Full periods and one partial
period give O(N/sqrt(log N)) exceptions to a gap-five contact by t, by a
union bound. The quadratic deadline follows on a relative density-one subset.

The odd exit and its arithmetic scale
-------------------------------------
Let r=v2(9^(K+1)+1111), t=r-3 and 8*(9X_K+140)=2^r*w with w odd. On the
prescribed class X_K=212 mod 256, so t>=8. In the coordinate with denominator
9 the target signed numerator -140 follows -70,-35,-48,-24,-12,-6,-3,0
with two odd departures. It then stays zero. Binary lifting gives T^t(X_K)=w
with exactly two odds. Alternatively the odd input at clock seven is
z=(3^(h+1)+29)/1024 and 3z+1=2^(r-10)*w.

Bugeaud, Theorem 2, applies to 9^((h+2)/2)-(-1111) at modulus 8. Both bases
are 1 modulo 8, g=1, the second exponent is 1, and 1111=11*101. Take A1=9,
A2=1111 and the independent-base table parameter 8. The parameter b' is<h;
max(log b'+log log 8+0.64,8 log 8)<log h+2 for H>=57. Converting v8 to v2
costs a factor 3 and a remainder <=2. The squared-log coefficient becomes
3*27.4*log(9)*log(1111)/log(8)^4<68. It proves the requested 128 bound;
also log h+2<1.2H and B=t+H^2<100H^2<4h. All logs here are natural.
Reference: https://doi.org/10.1023/A:1015825809661.

A decision at one exact exit depth
----------------------------------
Write a_d=-(9^(d+1)+1111)/(8*9^(d+1)). With the odd denominator fixed,
T^t(X_(K-d))=s_d+3^j*w where s_d=T^t(a_d), j=p_t(a_d)-2d-2. Indeed
9^(d+1)*X_(K-d)=2^t*w-140-9*X_d; apply the affine lift along t parity
digits. When s_d=1 and j=1, the two exit states are w and 3w+1, with the
required difference in odds after one more step. Scan 5<=d<=(r-6)/2.
The general positive implication and four depth checks are in
CollatzQuadraticExit.lean. Every r>=11 is attained on one arithmetic
progression by v2(9^(K(H)+1)-9^(K(H')+1))=5+v2(H-H') for same-parity H.

If the scan misses an r, no fixed number of further steps covers its whole
exact depth, even allowing a different d at every H. Impose the signed exit
w=-1/3 to any desired binary precision by the same valuation identity. The
target goes to zero in one odd step. The signed visitor at exit is then
s_d-3^(j-1). For j>=1 it is an integer; only zero has an integer trajectory
to zero. If already zero, equality of adjusted counts after the target odd
step requires j=1, hence s_d=1. For j=0 the value is positive. For j<0 a
positive s_d is >=3^j by its denominator. A negative s_d means all previous
departures were even, since -1/3<a_d<0 for d>=5 and the first odd departure
makes it positive. Then -1/3<s_d-3^(j-1)<0, which cannot hit zero either.
At a fixed test clock only finitely many d are possible. A positive lift
with the same parity digits and matching adjusted counts would give the same
signed meeting, because the two affine slopes in the shared parameter agree.
In fact each actual H shadows this reference through exactly the next
s=v2(3w+1) parity digits. Thus existence of a balanced contact through t+s
is equivalent to passing the finite r-test. This rules out an add-on depending
only on r at a failing depth and leaves the H^2 add-on open.

There is a direct proof of necessity on the actual orbit. Let o be the
visitor's odd count during those s steps, with nonnegative affine offset C.
Persist any proposed meeting to t+s. Clearing 2^s and using adjusted odds
gives 3^o*S+C=1 and p_t(a_d)+o=2d+3. If S>0 and o>=1, then C>=1,
which is impossible. If S<=0 then p_t(a_d)=0 and S>-1/3. In that case
o=2d+3>=13 and C>=3^o-2^o gives 3^o*S+C>1. Hence o=0, C=0 and S=1.
CollatzQuadraticRun.actual formalizes both directions for the actual inputs.
The new a_d also satisfy a_d=9*a_(d+1)+1 and v2(a_d-a_e)=v2(d-e).
The same adjacent-run proof bounds the number of these passing r<=L by
O(L/sqrt(log L)). At every other exact r the next stretch of s shortcuts
is entirely excluded, and s can be arbitrarily large on that depth.

An infinite subfamily with unbounded first meeting clocks
---------------------------------------------------------
For H=236031769657 mod 2^40 let c=6787109676 and R=v2(X_K+c). Theorem
CollatzFinalFirst.first_row puts the first balanced meeting at R+2, gap 8
or 9; every arbitrarily large R>=42 is attained by binary lifting. Here
R+3=v2(9^K-(1-8c)). Apply Chim, Theorem 2.1, with p=2, D=g=1, Z1=4,
C=4250, A1=9, A2=8c-1. The second base has absolute value 54296877407,
which is coprime to 3 and greater than 1. The bound is
  8500*(2*log(2)+4.85)*log(9)*log(A2)/log(2)^3 * U,
where U=max(log b'+log log 2,1000 log 2,180*(2 log 2+4.85)*log 2) and
b'=K/log(A2)+1/log(9). The coefficient is <9000000 and U<2H on this
progression. Therefore R+2<18000000H<H^2 at every member. The same theorem
at the fixed base -1111 gives r=O(H), so B=H^2+O(H) on the full class.
For a fixed r, it likewise bounds v2(3w+1)+r=v2(27*9^K+3333+2^r)=O_r(H)
using the independent second base -(3333+2^r)/27. That particular rational
shadow alone cannot last H^2 steps for arbitrarily large H at that fixed r.
Uniformly for H>=1000, log(3333+2^r)<r, the coefficient before log(A2)
is <350000, and U<2H, so r+s<700000*r*H. Two possible exponents H<H' with
s>=H^2 and s'>=H'^2 must differ by more than 2^(H/700000-5), by LTE.
The --shadow-bits check uses exact binary lifting and this bound to test
this particular obstruction up to H<2^n, without searching that entire range.
Reference: https://doi.org/10.1016/j.jnt.2024.07.012.

Exact word criterion for the entire quadratic test
--------------------------------------------------
For a word with odd positions i_0<...<i_(p-1) in [0,t), put
  C=sum(2^i_j * 3^(p-1-j)),  D=8C-3^p.
Its endpoint satisfies 8*2^t*T^t(X_K)=3^(2K+p)+D. Thus an earlier word
with p+2d odds is balanced exactly when it represents this same D. Conversely,
a word at that count representing D gives an integer endpoint at X_(K-d).
Divisibility by 2^t is enough to identify a word: reducing modulo 2 gives
the first digit, then divide by 2 and repeat. This proves the converse
without iterating any earlier orbit. For a candidate count j, greedily recover
the odd positions from (D+3^j)/8. Its valuation gives the first position;
subtract the term with coefficient 3^(j-1) and repeat. The representation
must exhaust the sum after j positions, all strictly increasing and <t.
Also i_l>=l gives D>=7*3^j-8*2^j, reducing the gap range exactly.

The bank has 41088 consecutive positions from H=57 through H=2629625.
There are 40874 positive certificates, including all 1558 positions through
H=99705. At H=99769, r=12 and B=9953853370. The all-gap verifier and the
positive bank make distinct claims; an absent row never asserts a missed B.
At clock 8388608 this H gives p=4194648. The ordinary even-count cap
2096980 falls to 548987 by the exact intercept bound. All possible gaps
miss. A further search tested 5<=d<=20000 through clock 67108864 without
a hit. This latter search has a restricted gap range.

For the later alternatives, measure the target clock from X_K. If h>=6t+20,
then X_K/2^t is greater than both q/128 and 2^t*Z, Z=(3^((2h+8)/3)-17)/8.
Hence direct cutoff and Z are out of range with both clocks <=t. An ordinary
meeting of normalized powers at clocks a,b<=t must be balanced at a=b: in
8*2^a*T^a(X_K)=3^(h+p)+D_a and the corresponding visitor identity one has
|D_i|<8*3^i. The common state exceeds 5*3^t, so both leading powers are
divisible by 3^(t+3). After clearing to 2^t their difference is divisible
by 3^(t+3) and has absolute value less than 16*3^t. It vanishes; compare
the factors of 2 and then the powers of 3. This applies to each exhaustive
negative short-clock test here. The full 4h search is a separate horizon.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def log_interval(n):
    """Rational interval for log(n) by the atanh series after binary scaling."""
    def series(y):
        total = 2*sum((y**(2*j+1)/(2*j+1) for j in range(16)), Fraction(0))
        return total, total+2*y**33/(33*(1-y*y))
    k = n.bit_length()-1
    ll, lu = series(Fraction(1,3))
    lo, hi = series(Fraction(n-(1 << k),n+(1 << k)))
    return k*ll+lo,k*lu+hi


def check_constants():
    ln2_low, ln2_hi = log_interval(2)
    ln3_hi = log_interval(3)[1]
    ln9_hi = log_interval(9)[1]
    coeff = 3*Fraction(274,10)*ln9_hi*log_interval(1111)[1]/(3*ln2_low)**4
    chim = 8500*(2*ln2_hi+Fraction(485,100))*ln9_hi/ln2_low**3
    require(coeff < 68 and chim < 350000, 'two-log constants')
    require(chim*log_interval(54296877407)[1] < 9000000, 'bracket coefficient')
    require(1000*ln2_hi < 800 and 180*(2*ln2_hi+Fraction(485,100))*ln2_hi < 800,
            'bounded terms of the height parameter')
    require(2*ln2_hi+2 < (Fraction(6,5)-ln3_hi)*57, 'log(h)+2 bound')
    require(ln3_hi+11*ln2_hi < 11, 'log(3333+2^r) bound')


def power_nine(bits, exponent):
    return pow(9, exponent, 1 << bits)


def depth(H):
    require(H >= 57 and H % 64 == 57, 'requires H=57 mod 64')
    bits = 32
    while True:
        modulus = 1 << bits
        exponent = (pow(3, H, modulus) + 2) % modulus
        value = (pow(9, exponent, modulus) + 1111) % modulus
        if value:
            r = (value & -value).bit_length()-1
            require(r >= 11, 'exit before eight shortcuts')
            return r
        bits *= 2


def exponent_for_depth(r):
    require(r >= 11, 'r must be at least eleven')
    H = 57
    for bit in range(11, r+1):
        modulus = 1 << (bit+1)
        power = pow(9, pow(3, H, modulus)+2, modulus)
        if (power+1111-(1<<r)) % modulus:
            H += 1 << (bit-5)
    require(depth(H) == r, 'wrong exponent lift')
    return H, 1 << (r-4)


def next_run(H, r):
    bits = r+32
    while True:
        modulus = 1 << bits
        K = (pow(3,H,modulus)+1) % modulus
        residue = (27*pow(9,K,modulus)+3333+(1 << r)) % modulus
        if residue:
            s = (residue & -residue).bit_length()-1-r
            require(s >= 1, 'second valuation at an inexact depth')
            return s
        bits *= 2


def shadow_audit(bits):
    """Exclude a next run of H^2 or longer. All other reasons for failure remain."""
    require(bits >= 7, 'range must include the first exponent class')
    limit = 1 << bits
    root, r = 57, 11
    checked, longest = 0, (0,0,0)
    while root < limit:
        modulus = 1 << (r+1)
        value = (pow(9,pow(3,root,modulus)+2,modulus)+1111) % modulus
        require(value in (0,1 << r), 'invalid binary lift')
        half = 1 << (r-5)
        exact = root if value else root+half
        if value:
            root += half
        # These are all the exact-r exponents not settled by the linear bound.
        for H in range(exact,min(limit,700000*r),2*half):
            s = next_run(H,r)
            require(s < H*H, f'run reaches the deadline: H={H}, r={r}, s={s}')
            checked += 1
            if s > longest[0]:
                longest = s,H,r
        r += 1
    return checked, longest, r, root.bit_length()


@lru_cache(maxsize=1)
def byte_words():
    words = []
    for residue in range(256):
        x, count = residue, 0
        for _ in range(8):
            odd = x % 2
            x = (3*x+1)//2 if odd else x//2
            count += odd
        words.append((x, 3**count, count))
    return words


@lru_cache(maxsize=2048)
def pow3(n):
    return 3**n


def replay(x, clock, mul=int.__mul__, three=pow3):
    """Return the landing and odd count, recombining two exact affine maps."""
    if clock <= 480:
        count = 0
        words = byte_words()
        for _ in range(clock//8):
            low, factor, odds = words[x & 255]
            x = factor*(x >> 8) + low
            count += odds
        for _ in range(clock % 8):
            odd = x % 2
            x = (3*x+1)//2 if odd else x//2
            count += odd
        return x, count
    left = 8*(clock//16)
    right = clock-left
    start_low = x & ((1 << left)-1)
    low, first_count = replay(start_low, left, mul, three)
    midpoint = low + mul(x >> left, three(first_count))
    end, second_count = replay(midpoint & ((1 << right)-1), right, mul, three)
    return end+mul(midpoint >> right, three(second_count)), first_count+second_count


def exponent(H, d, clock):
    if 2*H < clock:
        return (3**H+1-d) % (1 << clock)
    return (pow(3, H, 1 << clock)+1-d) % (1 << clock)


def valid_gap(H, d):
    return d >= 5 and (d.bit_length() <= H or d <= 3**H)


def verify(H, clock, d, power=power_nine, mul=int.__mul__, three=pow3):
    require(valid_gap(H, d), 'unlicensed gap')
    require(1 <= clock <= H*H+depth(H)-3, 'clock outside deadline')
    v = power(clock+3, exponent(H, d, clock))
    require(0 < v < (1 << (clock+3)) and v%8==1, 'power residue')
    low = (v-1)//8
    high = (mul(three(2*d), v)-1)//8
    target, p = replay(high, clock, mul, three)
    visitor, j = replay(low, clock, mul, three)
    require(target == visitor and j == p+2*d, f'failed H={H}, clock={clock}, gap={d}')
    return p, j


def gap_ceiling(x, end, p, t):
    """Exact intercept inequality for a balanced candidate's total odd count."""
    intercept = (end << (t+3)) - 3**p*(8*x+1)
    lo, hi = -1, (t-p)//2+1
    while hi-lo > 1:
        gap = (lo+hi)//2
        j = p+2*gap
        if 7*3**j - (8 << j) <= intercept:
            lo = gap
        else:
            hi = gap
    return lo


def all_hits(H, t):
    require(t > 0 and H >= 57 and H%64 == 57, 'invalid clock or exponent class')
    mod = 1 << (t+3)
    high_power = pow(9, exponent(H,0,t), mod)
    high = (high_power-1)//8
    end, p = replay(high,t)
    bound = gap_ceiling(high,end,p,t)
    if bound >= 5 and not valid_gap(H,bound):
        bound = 3**H
    hits = []
    top = high_power
    inverse = pow(9,-1,mod)
    for d in range(1,bound+1):
        top = (top*inverse) % mod
        if d < 5:
            continue
        landing, j = replay((top-1)//8,t)
        if j != p+2*d:
            continue
        carry = (9**d*top-high_power)//mod
        if landing == end+3**p*carry:
            hits.append(d)
    return p, (t-p)//2, bound, hits


def represents(intercept, odds, clock):
    """Recover increasing odd positions from the target intercept alone."""
    total, residue = divmod(intercept+3**odds, 8)
    if residue:
        return False
    weight = 3**(odds-1) if odds else 1
    previous = -1
    for _ in range(odds):
        if total <= 0:
            return False
        position = (total & -total).bit_length()-1
        if not previous < position < clock:
            return False
        total -= weight << position
        previous = position
        weight //= 3
    return total == 0


def word_hits(H, t):
    high = (pow(9, exponent(H,0,t), 1 << (t+3))-1)//8
    end, p = replay(high,t)
    bound = gap_ceiling(high,end,p,t)
    D = (end << (t+3))-3**p*(8*high+1)
    require(represents(D,p,t), 'target word reconstruction')
    return [d for d in range(5,bound+1) if valid_gap(H,d) and represents(D,p+2*d,t)]


def signed_depths(max_r):
    """All one-step certificates at the odd exit w through the specified r."""
    rows = {}
    for d in range(5,(max_r-6)//2+1):
        den = 9**(d+1)
        num = -(den+1111)//8
        count = 0
        for t in range(max_r-2):
            if count == 2*d+3 and num == den:
                rows.setdefault(t+3,[]).append(d)
                break
            if count > 2*d+3:
                break
            if num%2:
                count += 1
                if den>1:
                    den //= 3
                    num = (num+den)//2
                else:
                    num = (3*num+1)//2
            else:
                num //= 2
    return rows


def check_depth_witness(r, d):
    t = r-3
    denominator = 9**(d+1)
    numerator = -(denominator+1111)//8
    count = 0
    for _ in range(t):
        if numerator % 2:
            numerator = (3*numerator+denominator)//2
            count += 1
        else:
            numerator //= 2
    require(numerator == denominator and count == 2*d+3, 'fixed-denominator signed replay')
    shift = (9**d-1)//8
    w = ((140+9*shift)*pow(2,-t,denominator)) % denominator
    if w%2 == 0:
        w += denominator
    for core in (w+2*denominator,w+4*denominator):
        earlier, remainder = divmod((core << t)-140-9*shift,denominator)
        require(earlier>0 and not remainder, 'common positive representative')
        high = 9**d*earlier+shift
        require(replay(high,t) == (core,2), 'positive target')
        require(replay(earlier,t) == (3*core+1,2*d+3), 'positive visitor')


def check_bank(path, maximum=None, power=power_nine, mul=int.__mul__, three=pow3):
    cases = json.loads(Path(path).read_text(encoding='utf8'))
    ordered = []
    for index, row in enumerate(cases):
        if row is not None:
            t, d = row
            if maximum is None or t <= maximum:
                ordered.append((t, d, 57+64*index))
    for t,d,H in sorted(ordered):
        verify(H,t,d,power,mul,three)
    return len(ordered), cases.count(None)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--bank',type=Path)
    parser.add_argument('--max-clock',type=int)
    parser.add_argument('--H',type=int)
    parser.add_argument('--clock',type=int)
    parser.add_argument('--gap',type=int)
    parser.add_argument('--depths',type=int,default=1024)
    parser.add_argument('--shadow-bits',type=int)
    args = parser.parse_args()
    check_constants()
    if args.shadow_bits is not None:
        print('direct checks, largest directly checked run (s,H,r), terminal depth and root bits',
              shadow_audit(args.shadow_bits))
    elif args.bank:
        print('verified witnesses, uncertified rows', check_bank(args.bank,args.max_clock))
    elif args.H is not None:
        r = depth(args.H)
        clock = args.clock if args.clock is not None else r-3+args.H**2
        print('H, exit depth, clock', args.H,r,clock)
        if args.gap is not None:
            print('target and visitor odds',verify(args.H,clock,args.gap))
        else:
            print('target odds, parity bound, intercept bound, hits',all_hits(args.H,clock))
    else:
        for t, expected in [(1957,[]),(1958,[13,16,34,35,37]),(3259,[9,13,16,34,35,37])]:
            profile = all_hits(57,t)
            require(profile[3] == expected, 'H=57 all-gap audit')
            require(word_hits(57,t) == expected, 'independent integer word audit')
            print('H=57',t,profile)
        rows = signed_depths(args.depths)
        for r, gaps in rows.items():
            for d in gaps:
                check_depth_witness(r,d)
        print('passing second depths',len(rows),'through',args.depths)
        for r,ds in sorted(rows.items())[:6]:
            H, modulus = exponent_for_depth(r)
            for d in ds:
                verify(H,r-2,d)
            print('r, gaps, H residue, modulus',r,ds,H,modulus)


if __name__ == '__main__':
    main()

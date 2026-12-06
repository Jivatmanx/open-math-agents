"""Independent integer checks for the Collatz Mersenne zero-prefix certificates.

Here h=2+2*3^H, m=(h+4)/3, q=(2^h-1)/3, Z=(9^m-17)/8, A=9^(m+1).
The upper source in a low row is B=3^(2m+d)-c. The B indices in the
printed table may lie on either side of 2m. Each finite check extends to
all binary lifts because the input stride is divisible by 2^clock.

The stopping argument

For odd W write W+1=2^r u with u odd and V=3^r u. At clock r the target,
the high neighbor 3W+2 and the low neighbor W-1 reach V-1, 3V-1 and V/3-1,
respectively. A supplied low state (W-2)/3 has the same last landing when
integral. If V=3 mod 4, the target and high state meet two steps later at
(3V-1)/4. If V=1 mod 4, the target and low state meet at (V-1)/4. The
clock is finite for each actual positive W. This proves the new even-H row
at D=7 and the odd-H rows at D=8,12. Direct ordinary meetings settle
even H at D=8 and odd H at D=4,7,9,13. The D=8 even-H and D=4,7,9
odd-H meetings are literal X_k meetings.

At odd H, D=6 the high and low Mersenne arms come from X_m and X_(m+1)
when r>=3. The high arm also works at r=1,2 if V=3 mod 4. The cases left
by this test have W=5 mod 8 or W=3 mod 16. At odd H, D=11, the low
Mersenne X_(m-1) works when r>=3 and V=1 mod 4. These meetings are literal:
the common normalized clock is D+r+2, and 2^(D+r+3)<=2^(D+3)*(W+1)<2A
puts this clock below 2h for m>=20.

The cofactor accounting

Write J=2^(h-2)-1, so 3q=4J+3 and v3(J)=H+1. For H>=89 the following
three B states are certified under either prior.

* 3^(2m-4)-7 is reached from J-6 by 3(m-2) steps on the -7 cycle.
  Write J=6561a and use c=(729a-1)/2 and b=2187a-2. The cutoff source
  64a-1 reaches 2c in six steps. Both c and b are 7 mod 12 and below q.
  T^3(3c)=T^4(b), and 3b=J-6.
* 3^(2m-3)-10 is reached from 2J-5 in h-1 steps. If J=9^45 u, the cutoff
  source 2*8^45*u-5 reaches 2J-5 in 135 steps around the -5 cycle.
* 3^(2m-7)-7 is reached from 2^(h-7)-5 in 3(m-4)+1 steps. Under the
  restricted index prior this source itself fits below (8q-1)/128.
  For the numerical prior put P=2^h, a=(P-544)/432 and b=(P-652)/324.
  Then 128a<q, T(b)=2a, b=1 mod 6, b<q, and
  T^9(3b)=T^4(P/128-5). The separate check for 3<=H<89 uses the earlier
  catalogue and verifies its actual heights and clocks.

What a fixed-shift theorem supplies

Petojević and Tamura, arXiv:2611.39424, Theorem 13.19, bound the
Haar probability of missing balanced coalescence of a binary shortcut
pair at fixed displacement 2 through clock t by O(1/sqrt(t)). This is a
finite-cylinder event modulo 2^t. On a fixed exact-D stratum H occupies
one class modulo 2^(D-2). For H,H' on this class the valuations satisfy
v2(Z(H)-Z(H'))=3+v2(H-H'). This follows from v2(9^a-9^b)=3+v2(a-b)
and m=2+2*3^(H-1). Thus exactly one cylinder modulo 2^(D+1) is sampled
uniformly at every deeper finite level. The conditional missing fraction
at a fixed t>=D+1 is at most 2^(D+1) times the unconditional bound.
Counting periods of length 2^(t-3) and taking t=floor(log2(N)/2) gives
O_D(N/sqrt(log N)) possible failures of the literal 2h rule up to H=N.
Discarding H<sqrt(N) lets the same estimate use the smaller individual
deadline ceil(log2 H). More generally any individual deadline tending to
infinity gives conditional density one, by taking the limit first at fixed
t. The density statement does not decide the exceptional individual H.

A bounded-tail obstruction inside even D=4

For any fixed clock cap choose 9^m sufficiently close to 91/27 in the
2-adic integers. This is realized by arbitrarily large even H because
91/27=65 mod 128, m=8 mod 16, and both finite-level maps above fill the
specified residue cylinders. Now A-73 is 2^7 times an odd 2-adic unit,
so the exact depth is four. At 9^m=91/27 the signed target reaches 0.
All three supplied post-rise source seeds reach the positive 1,2 cycle.
Each normalized visitor with index m+d starts at ((91/27)*9^d-1)/8,
strictly above -1/8 and nonzero, and never reaches 0. A putative bounded
meeting for infinitely many such H would imply an identical affine meeting
after fixing the clocks, gap and parity words. The gap is bounded by the
ordinary factor-of-two step bounds. Evaluation at the signed rational
therefore excludes every such meeting. The direct cutoff is also missed
through any fixed cap for large H. The cap here is measured on the
normalized arms. It does not exclude a longer ordinary route.

A different cutoff source succeeds on this very cylinder: when
27*9^m=91 mod 2^24 (H=178460 mod 262144), T^21 Z equals
T^24(3^(2m-13)-10), which is reached from 3*2^(h-17)-10.
The common value is (27*9^m-91)/2^24. The literal catalogue deadline and
the original final tripling at 8q-1 remain separate obligations.
"""

from fractions import Fraction
from pathlib import Path
import json


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def run(x, t):
    p = 0
    for _ in range(t):
        if x % 2:
            x = (3*x+1)//2
            p += 1
        else:
            x //= 2
    return x, p


def high_rows():
    for pole, a, d, core, offset, b, H0 in (
        (73,9,3,3,5,12,54), (73,17,5,2,7,21,5814), (41,14,5,4,5,19,1439)
    ):
        M = 2**(a+3)
        K = 9**(d+1)
        R = (pole*pow(K,-1,M))%M
        left = []
        right = []
        for w in (R,R+M):
            left.append(run((9**d*w-17)//8,a))
            right.append(run(core*w-offset,b))
            require(left[-1][0]==right[-1][0]==(K*w-pole)//M,"upper contact")
        require(left[0][1]==left[1][1]==2 and right[0][1]==right[1][1],"fixed counts")
        require((9**d*M//8)%2**a==0 and core*M%2**b==0,"cylinder size")
        period=2**(a-3)
        residues=[H%period for H in range(1,period+1)
                  if pow(9,3+2*pow(3,H-1,M),M)==pole]
        require(residues==[H0],"complete exponent class")
        print("source row",pole,a,H0,period,left[0][1],right[0][1])


def ancestors(C,r):
    """At level zero, return the integer offsets and number of odd inverses."""
    pairs={(C,0)}
    for j in range(r-1,-1,-1):
        pairs=pairs | {((s+2**j)//3,p+1) for s,p in pairs if (s+2**j)%3==0}
    return pairs


# A row starts at 3^(2m+d)-c. The source clock is D+3 at W and D+4 at T(W).
ARMS = (
    (73,8,-2,1,"next"),(41,4,2,1,"next"),(41,7,0,1,"next"),
    (41,9,-2,1,"next"),(41,13,-4,7,"next"),
    (73,7,-3,1,"high"),(73,7,-3,10,"third"),
    (41,8,-3,1,"high"),(41,8,-3,10,"low"),
    (41,12,-4,7,"high"),(41,12,-7,7,"low"),
)


def low_arms():
    for pole,D,d,c,kind in ARMS:
        M=2**(D+4)
        f=3**(2-d)
        R=((pole+M//2)*pow(f,-1,M))%M
        t=D+3+(kind=="next")
        for x in (R,R+M):
            W=(f*x-pole)//(M//2)
            require(W%2==1,"exact depth")
            dest={"next":(3*W+1)//2,"high":3*W+2,"low":W-1,"third":(W-2)//3}[kind]
            require(kind!="third" or W==3*dest+2,"lower third")
            landing,p=run(x-c,t)
            require(landing==dest and M%2**t==0,"affine arm")
        if kind=="next":
            # T(W)=(3^(2m+3) - (3*pole-2^(D+3)))/2^(D+4).
            require((c,3-d) in ancestors(3*pole-M//2,D+4),"ordinary inverse word")
        print("low arm",pole,D,d,c,kind,t,p)


def prices():
    # Check the high-depth source licenses on a complete affine progression
    # P=2^h with h>=56 and P=4 modulo 27.
    for u in (4,31):
        P=(1<<18)*u
        q=(P-1)//3
        source=3*(P//32)-5
        b=6*q-83
        c0,c1=(P//64-1)//3,P//16-3
        require(b%12==7 and b<8*q-1 and 128*(P//1024-1)<q,"high restricted price")
        require(run(b,19)[0]==run(P//1024-1,8)[0] and run(3*b,12)[0]==run(source,6)[0],
                "high restricted arms")
        require(c0%6==c1%6==1 and 0<c0<c1<q,"high numerical prices")
        require(run(c0,1)[0]==P//128 and run(c1,3)[0]==run(3*c0,1)[0]
                and run(3*c1,5)[0]==run(source,4)[0],"high numerical arms")
    # P=2^h; P=4 modulo 243 from H>=4 and P=0 modulo 2048.
    for P in (440320,440320+497664):
        q=(P-1)//3
        a=(P-544)//432
        b=(P-652)//324
        source=P//128-5
        require(0<128*a<q and 0<b<q and b%6==1,"low numerical price")
        require(run(b,1)[0]==2*a and run(3*b,9)[0]==run(source,4)[0],"low price arms")
        require(128*source<8*q-1,"low Psi cutoff")
    # J=2^(h-2)-1. Write J=6561a with a=15 mod 16, as happens for H>=7.
    for a in (15,31):
        J=6561*a
        q=(4*J+3)//3
        c=(729*a-1)//2
        b=2187*a-2
        require(0<128*(64*a-1)<q and 0<c<b<q,"boundary prices")
        require(c%12==7 and b%12==7,"boundary licenses")
        require(run(64*a-1,6)[0]==2*c and run(3*c,3)[0]==run(b,4)[0]
                and 3*b==J-6,"boundary bridges")
    require(3*256*8**45<4*9**45,"ordinary 45-block source below cutoff")


def residual_table():
    data=((73,3,3,5,3,[(49,27),(20,9),(10,9),(5,9),(1,3)]),
          (41,5,4,5,5,[(4106,729),(2053,729),(905,243),(412,81),(206,81),
                        (103,81),(38,27),(19,27),(5,9),(1,3)]))
    for pole,g,c,j,extra,table in data:
        f=9**(g+1)
        for D,(off,div) in enumerate(table,4):
            M=1<<(D+4)
            R=(pole+M//2)*pow(f,-1,M)%M
            require(c*M%(1<<(D+extra))==0,"residual cylinder size")
            for x in (R,R+M):
                W=(f*x-pole)//(M//2)
                val,_=run(c*x-j,D+extra)
                require(div*val+off==W,"residual affine endpoint")


def long_odd_catalogue():
    # For D=6 the higher bracket arm is an earlier X_m orbit. When r=v2(W+1)
    # is at least three, its lower arm comes from X_(m+1). At D=11 the
    # available lower arm for r>=3 comes from X_(m-1).
    D=6
    M=1<<(D+3)
    R=41*pow(9,-1,M)%M
    for x in (R,R+M):
        W=(9*x-41)//M
        require(run(x-1,D+3)[0]==3*W+2,"long-run higher Mersenne")
    for D,f in ((6,1),(11,81)):
        M=1<<(D+6)
        R=(41-(1<<(D+3)))*pow(f,-1,M)%M
        for x in (R,R+M):
            v=(f*x-41+(1<<(D+3)))//M
            require(run(x-1,D+6)[0]==9*v-1,"long-run lower Mersenne")


def smaller_H():
    from one_odd_mersenne import signature
    bank=json.loads(Path(__file__).with_name("one_odd_meetings.json").read_text(encoding="utf8"))
    for H in range(3,89):
        h=2+2*3**H
        m=(h+4)//3
        if H==3:
            require(128*run((9**m-17)//8,58)[0]<(2**h-1)//3,"finite base")
        else:
            t,d=bank[H-4]
            require(t<=2*h and 1<=2*(m+d)<=h-9,"finite clocks")
            p,b=signature(m%(1<<t),2,t)
            p2,b2=signature(m%(1<<t)+d,0,t)
            require(p==2*d+p2 and b==b2,"finite lower source")
    print("all prescribed exponents 3 <= H < 89")


def shadow():
    # The normalized target reaches zero. The three post-rise signed visitors
    # reach the positive 1,2 cycle. None can meet it at any later clock.
    a=Fraction(91,27)
    def signed_trace(x,t):
        for _ in range(t):
            x=(3*x+1)/2 if x.numerator%2 else x/2
        return x
    require(signed_trace((a-17)/8,5)==0,"even D=4 target shadow")
    for x,t,v in ((3*a/9**3-5,15,1),(2*a/9**5-7,27,2),(4*a/9**5-5,23,1)):
        require(signed_trace(x,t)==v,"visitor shadow")
    M=1<<24
    n=91*pow(3**16,-1,M)%M
    for k in (n,n+M):
        source,ps=run(k-10,24)
        target,pt=run((3**13*k-17)//8,21)
        require(target==source==(3**16*k-91)//M and (pt,ps)==(3,16),"new D=4 source")
    require(pow(9,2+2*pow(3,178459,M),M)*27%M==91,"new source H class")


if __name__=="__main__":
    high_rows()
    low_arms()
    residual_table()
    long_odd_catalogue()
    prices()
    smaller_H()
    shadow()

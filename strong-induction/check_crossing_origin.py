"""Exact first-crossing, product and mixed-prefix checks. Python 3."""
from decimal import Decimal, localcontext
from fractions import Fraction


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def native(k):
    return (9**k-1)//8


def valuation2(n):
    return (n & -n).bit_length()-1


def strict_level(weight, p, t, x):
    return weight+2*p-t-x.bit_length()


def has_proper_word(e, y):
    for d in range(((3**e-2)//y).bit_length()):
        u = (y << d)+1
        ell = 0
        while u % 3 == 0:
            u //= 3
            ell += 1
        charge = u << ell
        if ell and charge < (1 << e) and charge % 9 == 4:
            return True
    return False


def check_product(H, steps):
    e = 2+2*3**H
    x = (3**e-1)//8
    R = ((2**e-1)//3+127)//128
    p = rem = 0
    product = Fraction(1)
    above = True
    for t in range(steps+1):
        above = above and x >= R
        r = valuation2(x+1)
        u = (x+1) >> r
        numerator = u << (t+r+3)
        denominator = 3**(e+p)
        assert numerator-denominator == 7*3**p + 8*rem > 0
        ratio = Fraction(numerator, denominator)
        assert ratio == Fraction(3**e-1,3**e)*Fraction(x+1,x)*product
        assert max(t+r+3,e+p) <= 3*(e+t)
        if above:
            with localcontext() as ctx:
                ctx.prec = e+40
                log_form = (Decimal(ratio.numerator)/Decimal(ratio.denominator)).ln()
                assert 0 < log_form <= (1+Decimal(p)/3)/R
        if x & 1:
            product *= Fraction(3*x+1,3*x)
            p += 1
            rem *= 3
        else:
            rem += 1 << t
        x = T(x)


def trace_levels(H):
    K = 3**H+1
    e = 2*K
    q = (2**e-1)//3
    R = (q+127)//128
    x = native(K)
    p = t = 0
    N = strict_level(4*K,p,t,x)
    previous = None
    recent = []
    blocks = rises = falls = flats = 0
    witness = None
    while x >= R and x > 1:
        if t > 20*e+10000:
            raise RuntimeError("finite audit horizon exhausted")
        old = x
        p += x & 1
        x = T(x)
        t += 1
        new = strict_level(4*K,p,t,x)
        assert new in (N,N+1)
        if N == new:
            continue
        N = new
        J = 4*K+2*p-t-N
        assert old & 1 and 2*x == 3*old+1 and x%3 == 2
        assert 3*(1<<J) < 4*x and x < (1<<J)
        assert not (q<=128*x and 120*x<q)
        if e>=10:
            assert x >= 3*(1<<(e-9))+2
            if x <= 4*R:
                assert J == e-7 and x <= (1<<(e-7))-3
        if previous is not None and R >= 7:
            t0,p0,J0,y0 = previous
            o = p-p0
            v = t-t0-o
            assert o in (2,3) and J-J0 == o-v-1
            recent = (recent+[o])[-3:]
            assert recent != [2,2,2]
            if R>=64:
                assert recent[-2:] != [3,3]
            blocks += 1
            rises += J > J0
            falls += J < J0
            flats += J == J0
            if witness is None and J>J0 and v and t < 100:
                witness = (t0,t,o,v,J0,J,y0,x)
        previous = (t,p,J,x)
    return blocks,rises,falls,flats,witness


def actual_residue(H,k):
    idx = (1+pow(3,H,1<<k)) % (1<<k)
    return (pow(9,idx,1<<(k+3))-1)//8


def mixed_lift(n,minimum=1):
    k = 3*n+2
    H = minimum if minimum%2 else minimum+1
    assert (actual_residue(H,3)+20)%8 == 0
    for s in range(3,k):
        if (actual_residue(H,s+1)+20) % (1<<(s+1)):
            H += 1<<(s-2)
        assert (actual_residue(H,s+1)+20) % (1<<(s+1)) == 0
    return H


def audit():
    for e in range(10,25,2):
        q = ((1<<e)-1)//3
        R = (q+127)//128
        assert 3*R == (1<<(e-7))+1
        for y in range((q+127)//128, (q+119)//120):
            J = y.bit_length()
            assert 4*y <= 3*(1<<J)
    for H in range(1,65):
        jmod = pow(3,H,8)
        assert jmod in (1,3)
        square = pow(9,1+pow(3,H,3),7)
        assert (square+31)%7 == 5 and (square+47)%7 == 0
    for H in range(1,8):
        V = native(3**H)
        x, p, t = V, 0, 0
        while p < 3:
            assert x > 1
            p += x & 1
            x = T(x)
            t += 1
        assert (x << t) < 4*(9*V+1)
    assert 15*9>16*8 and 3*256**6>16*193**6 and 4**7<8*3**7
    for H in range(5):
        check_product(H,32)
    print("Exact product identities for H=0..4 and times 0..32; empty strips checked for even e=10..24.")
    total = [0]*4
    example = None
    for H in range(2,9):
        result = trace_levels(H)
        for i in range(4):
            total[i] += result[i]
        if example is None and result[4]:
            example = H,result[4]
    print("H=2..8 until first cutoff, complete blocks / rising / falling / flat:",total)
    print("First mixed rising example (H; clocks, odds, evens, dyadic exponents, states):",example)
    assert total == [11687,3164,5827,2696]
    x = native(28)
    for t in range(53):
        if 48 <= t <= 52:
            assert not has_proper_word(56, x)
        x = T(x)
    for n in (1,2,3,4,8,12,24,48,96):
        H = mixed_lift(n,n+5)
        bits = 3*n+2
        for j in (0,1,3):
            x = actual_residue(H+(j<<(bits-2)), bits)
            assert x == (1<<bits)-20
            word = []
            for _ in range(bits):
                word.append("O" if x & 1 else "E")
                x = T(x)
            assert "".join(word) == "EE"+"OOE"*n
        if n in (4,12):
            print(f"{n} OOE repetitions after two halvings: H={H} mod 2^{bits-2}")
    print("Actual exponent lifts tested through 96 repetitions at three representatives per class.")


if __name__ == "__main__":
    audit()

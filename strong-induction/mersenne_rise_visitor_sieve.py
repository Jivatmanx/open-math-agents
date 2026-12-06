"""A congruence test for a proper O^ell E^d visitor to either last Mersenne rise.

H>=2, J=H+1, h=2+2*3**H, q=(2**h-1)/3. Take i=1 or 2, e=h-2+i.
The target at clock 0<=a<=e is Y_a=3**a*2**(e-a)-1. A proper visitor
starts at 3v, where v=1 mod 6 and 0<v<q. We use the earlier odd-excess
and companion barriers that ell>a+H on these rises, hence ell>=a+J.
The two-block condition is
3**ell*u=2**d*Y_a+1 and 2**ell*u=3v+1<2**h, with 3 not dividing u.

Size gives d<h-2: the right-hand landing numerator is <3**h, while
2**(h-2)*Y_a>2**(2*h-4)>3**h for h>=20. Also ell>d-2, since
Y_a>2**(h-2) and 2**d*Y_a+1<(3/2)**ell*2**h.
The last clock a=e can also be disposed of without an odd-excess bound.
There Y_e=3**e-1; size forces d=0 on the upper rise and d<=1 on the
lower. At d=0 the source would be M_e itself, and at d=1 the lower
landing numerator 2*3**e-1 is a unit modulo 3.

At a=0 the upper M_h is divisible by 3, so it has no such visitor. For
the lower M_(h-1) put x=2**(3**H). Then Y_0=2*x*x-1=1 mod 3**J. Thus
d=3**H is forced by the order of 2 mod 3**J. But 2**d*Y_0+1
=(x+1)*(2*x*x-2*x+1) has valuation exactly J<=d-2.

For a>=1, D=2**a gives (D-2**i*3**a)*2**d=D mod 3**(J+a).
LTE forces an even d with v3(d)=a-1, so 2*3**(a-1)<=d<h-2 and
a<=H. There is one d modulo 2*3**(J+a-1), which exceeds h-2.
The two uniform searches below use a weaker common precision for speed.
The finite examples use all J+a digits for each a. For a=i the virtual
targets are 2 and 8, respectively: d+1>=3**J or d+3>=3**(J+1) by
LTE, contrary to the size bound.

There is also a uniform analytic consequence. For a!=i apply Chim,
Theorem 2.1, to 4**(d/2)-D/(D-2**i*3**a) at p=3. Both bases are
1 mod 3. The reduced denominator has an odd prime divisor: it is
3**a-2**(a-i)>1 if a>i, and 5 for (i,a)=(2,1). Thus the bases are
multiplicatively independent. Set log A1=ln(4), log A2=(a+2)*ln(3),
g=D_field=1. Equations (2.4)-(2.6) yield
J+a < 60000*(a+2)*max(1300,1+ln d).
If d<=100*H**2, then a+2<=3+ln d<8+2*ln H. For H>=2**36,
60000*(8+2*ln H)*max(1300,8+2*ln H)/H decreases and is already less
than 1 at 2**36. For 57<=H<2**36, 100*H**2<2**80 and the first
finite certificate applies. Therefore a proper visitor of this shape
has d>100*H**2 for H>=57. This concerns the visitor's halving count.
It is independent of the normalized balanced-clock conjecture.

References:
https://doi.org/10.1016/j.jnt.2024.07.012
https://github.com/Jivatmanx/open-math-agents/blob/704c034319ff2c3889b6bfe2f68e0e842d139798/strong-induction/CollatzCompanionBarrier.lean
https://github.com/Jivatmanx/open-math-agents/blob/32072a6810e2aae743b86c298e2fcfbc2fb9f333/strong-induction/CollatzMersenneShadow.lean
"""


def require(value, message):
    if not value:
        raise ValueError(message)


class EvenLog:
    """Lift the even exponent d in coefficient*2**d=target, one trit at a time."""

    def __init__(self, precision):
        self.precision = precision
        self.modulus = 3**precision
        self.levels = []
        period, increment, modulus = 2, 4, 3
        while modulus < self.modulus:
            modulus *= 3
            self.levels.append((modulus, period, increment))
            increment = pow(increment, 3, self.modulus)
            period *= 3

    def candidate(self, i, a, digits, maximum):
        require(1 <= digits <= self.precision, "invalid precision")
        target = 1 << a
        coefficient = target - (3**a << i)
        lhs = coefficient % self.modulus
        exponent = 0
        for modulus, period, increment in self.levels[:digits - 1]:
            for _ in range(3):
                if (lhs - target) % modulus == 0:
                    break
                exponent += period
                lhs = lhs * increment % self.modulus
            else:
                raise ValueError("exponent lift failed")
            if exponent > maximum:
                return None
        require((coefficient*pow(2, exponent, 3**digits)-target) % 3**digits == 0,
                "lift failed independent modular replay")
        require(2*3**(digits-1) > maximum, "more than one lift within cap")
        return exponent


def uniform_cap(power, precision):
    cap = 1 << power
    logarithm = EvenLog(precision)
    count, least_d = 0, 2
    while least_d <= cap:
        count += 1
        for i in (1, 2):
            require(logarithm.candidate(i, count, precision, cap) is None,
                    f"surviving row at i={i}, a={count}")
        least_d *= 3
    print(f"Modulo 3^{precision}: {2*count} rows exclude 1<=d<=2^{power} "
          f"on both rises for H>={precision-1}.")


def check_small_lifts():
    # Compare against direct enumeration over an entire reduced period.
    logarithm = EvenLog(6)
    period = 2*3**5
    for a in range(1, 7):
        target = 1 << a
        for i in (1, 2):
            hits = [d for d in range(0, period, 2)
                    if ((target-(3**a << i))*pow(2, d, 3**6)-target) % 3**6 == 0]
            require(hits == [logarithm.candidate(i, a, 6, period-1)], "direct check failed")


def full_examples():
    for H in (57, 121, 185, 249):
        J = H + 1
        cap = 2*3**H - 1
        logarithm = EvenLog(J + H)
        survivors = []
        for i in (1, 2):
            e = cap + 1 + i
            for a in range(1, H+1):
                d = logarithm.candidate(i, a, J+a, cap)
                if d is None:
                    continue
                modulus = 3**(J+a+8)
                n = (3**a*pow(2, e-a+d, modulus) - pow(2, d, modulus) + 1) % modulus
                require(n != 0, "increase ternary precision")
                ell = 0
                while n % 3 == 0:
                    n //= 3
                    ell += 1
                require(ell <= d-2, "survivor requires the full license and size test")
                survivors.append((i, a, d.bit_length(), ell))
        expected = [(2, 1, 90, 60)] if H == 57 else []
        require(survivors == expected, "unexpected full-range candidates")
        print(f"H={H}: both rises excluded at all clocks; congruence survivors {survivors}.")


if __name__ == "__main__":
    check_small_lifts()
    uniform_cap(80, 58)
    uniform_cap(1024, 664)
    full_examples()

"""A fixed-clock obstruction to licensing the smaller antecedent.

Write Z = 2^(h-2)-1, where h = 2 + 2*3^H. The smaller antecedent after
three shortcuts is 27Z+20. The cofactor at the original index is
b0 = (128/9)Z+7. For every fixed clock cap, for all sufficiently large H,
there is no b < b0 congruent to 7 modulo 12 whose triple meets 27Z+20
within that cap on both arms. This extra obstruction concerns the ordinary
arm following the last paid edge. The growing 2h deadline is still open.

Proof

Suppose meetings occur at bounded clocks for infinitely many H. Fix
clocks l,a and both parity words on an infinite subsequence, where l
is the clock from the triple. The two affine formulas force

    3b = alpha*Z + gamma,  alpha = 2^i 3^j > 0,  i = l-a.

Here gamma has denominator supported on 2 and 3, and alpha <= 128/3.
Since v3(Z) = H+1 tends to infinity and 3b is 3 modulo 9,
gamma is a dyadic rational congruent to 3 modulo 9. As Z tends to -1
in the 2-adic integers, the signed seed gamma-alpha is integral at 2
and is 1 modulo 4. The affine identity gives a simultaneous meeting of
the signed seeds with the same slopes. The target seed is -7. Its cycle
is (-7,-10,-5) with odd departures OEO. Its slope after a steps is
27*3^p/2^a, where p = 2 floor(a/3) + [a mod 3 >= 1].

First suppose gamma <= 0. If i >= 0, gamma is an integer. Perform the
first i steps on the head. Their parities agree with gamma because 3^j Z
is integral for large H. This produces a head with slope a pure power of
3 and a new constant T^i(gamma) <= 0, now at the same clock as the target's
start. Hence it suffices to deal with i <= 0 in this case.

If j >= 0 the signed seed is an integer with magnitude >= alpha. If
j = -d < 0, a signed meeting with the integer cycle requires at least d
odd departures to clear the exact ternary denominator. At that time the
slope is 2^(i-t) <= 1. The magnitude is a positive integer, so again it
is at least the current slope. The sign must stay negative to reach -7.

Stop at the first entry into the target cycle after this normalization.
The phase and slope must agree there, since they agree at the alleged
meeting and the cycle map is one-to-one. Every odd integer magnitude
before entry is >= 9. The smaller possibilities outside the cycle
are 1 and 3, which go to 1 under the magnitude map for negative seeds.
Each odd departure therefore retains at least 26/27 times the homogeneous
slope in the magnitude. Each even departure retains it exactly.
The number of steps since normalization is at most the target clock a,
since i <= 0. At entry, the magnitude is at least

    27 * (26/27)^a * 3^p / 2^a > 10.

For three additional target steps this bound grows by
(26/27)^3*(9/8)>1. All three initial phases exceed 10. This contradicts
the magnitudes 5, 7, and 10 on the target cycle.

Now suppose gamma > 0. A signed seed above -1 can never reach -7.
For j >= 0 the magnitude A = alpha-gamma is an integer: both terms
are dyadic and their difference is integral at 2. It satisfies
0 < A < alpha <= 128/3 and A = 3 modulo 4. When j >= 2 we also have
A = 6 modulo 9, giving A = 15. For j in {0,1}, negative i gives
alpha <= 3/2, and the finite check below leaves only A = 3 or 11.
All three signed seeds reach -1.

Finally put j = -d < 0. For i <= 0, alpha < 1, so the signed seed is
above -1. For i = 1, gamma is a positive integer at least 3, and alpha
is at most 2/3. For i >= 2, gamma is a positive integer equal to 21
modulo 36, by the binary head condition and its residue modulo 9.
The size bound and gamma < alpha force gamma = 21 and i >= 6. Its
first i steps are prescribed by 21. Its odd count is floor((i-3)/2),
and T^i(21) is 1 or 2. The strict price implies i <= 2d+4. Indeed
2^(2d+5)/3^d = 32*(4/3)^d >= 128/3. Equality would have d=1, i=7,
gamma=21, which makes b=b0 exactly. At clock i the signed seed is
therefore T^i(21)-3^(floor((i-3)/2)-d) >= 0. This completes the proof.

The exact ternary valuation used here follows from
v3(4^(3^H)-1)=H+1 by factoring successive differences of cubes.
"""

from fractions import Fraction


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def check():
    loss=Fraction(26,27)
    assert loss**3*Fraction(9,8)>1
    assert min(27,27*loss*Fraction(3,2),27*loss**2*Fraction(3,4))>10
    assert [n for n in range(1,43) if n%4==3 and n%9==6]==[15]
    short={a for j in (0,1) for i in range(6) if 3*(2**i*3**j)<=128
           for a in range(1,2**i*3**j) if a%4==3 and (2**i*3**j-a)%9==3}
    assert short=={3,11}
    for a in (*short,15):
        x=-a
        for _ in range(10):
            x=step(x)
        assert x==-1
    x=21
    orbit=[x]
    for _ in range(6):
        x=step(x)
        orbit.append(x)
    assert orbit==[21,32,16,8,4,2,1]
    print("Verified the three cycle bounds, the finite head cases and the path of 21.")


if __name__=="__main__":
    check()

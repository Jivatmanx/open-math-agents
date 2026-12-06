"""A mixed visitor to a Mersenne rise and two necessary all-word bounds.

Notation: J=H+1, h=2+2*3**H, D=2**(h-2)-1=3**J*U, 3*q=4*D+3.
Take i=1 or 2, e=h-2+i, and M_e=2**e-1. A proper cofactor b is
positive, 1 mod 6 and below q. Suppose T**s(3b)=T**a(M_e), 0<=a<=e.
The prior odd-excess theorem supplies P>=a+J for the visitor's P odd
departures. Put k=P-a-J. There is no restriction on the parity word.

Remove the first k odd departures up to and including the kth, using
zero steps for k=0. Write x for that landing. Isolate the last a steps
of the word, and let l be their number of even departures. This leaves
a middle word of t steps with exactly J+l odd departures. These cuts
are disjoint by their odd counts. The beginning of the last a steps
is z=2**i*3**l*D+c, where

    2**i*3**l-2**l <= c <= 2**i*3**l-1.

Indeed 2**a*(T**a(z)+1)=3**(a-l)*(z+1)+R; every even departure
adds 2**j at its clock j, and every odd triples the previous remainder.
Moving the even departures to the beginning maximizes R at
3**(a-l)*(2**l-1). The Mersenne arm has a odd departures and R=0.

Applying the same middle word to the integer gamma=x-2**(t+i)*U
lands at c. The two starting values differ by a multiple of 2**t,
so all t parities agree. Since c>0 and nonpositive integers stay
nonpositive under T, gamma>=1. Thus

    T**t(gamma)=c,                  3**(J+l)*gamma <= 2**t*c,
    2**(t+i)*U < 4*(3/2)**k*D,    gamma < 4*(3/2)**k.

For the strict size inequality use x+1 <= (3/2)**k*(3*b+1) and
3*b+1 < 4*D (b and q are 1 mod 6, so q-b>=6). The same middle
word gives 3**J*gamma < 2**(t+i). The visitor's total even count
E is at least (t-J-l)+l=t-J. In particular

    3**J*gamma < 2**(J+E+i).

For the benchmark J=610810 every gamma<=N=8736657 hits 1 after
at most 256 odd departures, as verified below. With such a gamma the
middle word must have entered the 1,2 cycle, since J+l>256. The
displayed interval for c forces i=1,l=0,c=1. If gamma first reaches 1
at clock tau with o odd departures, then t=tau+2*(J-o). In particular
t>=2*(J-256). If k<=36 then gamma<=N by size, and the lower bound on t
contradicts 2**(t+1)<2**2*(3/2)**k*3**J. If E<=357322 then again
gamma<=N, and E>=t-J>=J-512>357322. Consequently every proper visitor
at this H to either ascent has P>=a+610847 and E>=357323.

A constructive specialization targets a=1,i=2, where
Y=T(M_h)=6*D+5. Given T**t(c)=5 with exactly J+1 odd departures,
T**t(c+2**(t+1)*U)=Y. Conversely take the suffix of a visitor with
exactly J+1 odd departures, which exists by the earlier odd-excess
bound. Subtract 2**(t+1)*U from its start; the lift produces a positive
integer c reaching 5 with that word. A root for c alone does not root
the translated input. A successful prefix from an independently rooted
3b, or b and its proper license, closes the certificate.

Corresponding prior odd-excess results are CollatzMersenneShadow.lean,
CollatzCompanionBarrier.lean and CollatzRiseVisitorBlocks.lean. All
finite checks here use standard Python integers. No Collatz oracle is used.
"""
from array import array


def require(condition, message):
    if not condition:
        raise ValueError(message)


def step(n):
    return (3*n + 1) // 2 if n % 2 else n // 2


def profile(n, clock):
    odd = 0
    for _ in range(clock):
        odd += n % 2
        n = step(n)
    return n, odd


def check_positive_control():
    H, q, b = 2, 349525, 153253
    h = 2 + 2*3**H
    U = (2**(h-2) - 1) // 3**(H+1)
    target = 3*2**(h-1) - 1
    require(0 < b < q and b % 6 == 1, "ineligible cofactor")
    require(profile(b, 41)[0] == 2188 and 128*2188 < q, "lower certificate failed")
    require(profile(3*b, 15) == (7 + 256*U, 11), "wrong upper prefix")
    require(profile(7, 7) == (5, H+2), "wrong small orbit")
    require(profile(7 + 256*U, 7) == (target, H+2), "lift failed")
    require(profile(3*b, 22) == (step(3*q), 15), "ordinary meeting failed")

    # Label every positive input tested by its first contact with a rise,
    # or with 1. Reaching a labelled state determines the entire prefix.
    outcomes = {1: None}
    for e in (h-1, h):
        n = 2**e - 1
        for _ in range(e+1):
            outcomes[n] = n
            n = step(n)
    visitors = []
    for cofactor in range(1, q, 6):
        n = 3*cofactor
        trail = []
        while n not in outcomes:
            require(len(trail) < 10000, "unfinished positive-control path")
            trail.append(n)
            n = step(n)
        landing = outcomes[n]
        if landing is not None:
            visitors.append((cofactor, landing))
        for visited in trail:
            outcomes[visited] = landing
    require(visitors == [(b, target)], "unexpected proper visitor")
    print(f"H=2: checked {len(range(1, q, 6)):,} eligible cofactors; "
          f"the sole visitor is {b:,}, landing at {target:,}.")


def maximum_first_hit_odds(limit):
    # Once a path first drops below its starting integer, the remaining
    # exact first-hit count is already known by numerical induction.
    odds = array('H', [0]) * (limit+1)
    peak, record_holder = 0, 1
    for start in range(2, limit+1):
        n, local = start, 0
        while n >= start:
            if n % 2:
                n = (3*n + 1) // 2
                local += 1
                if local >= 10000:
                    raise ArithmeticError("unfinished first-hit computation")
            else:
                n //= 2
        value = local + odds[n]
        odds[start] = value
        if value > peak:
            peak, record_holder = value, start
    return peak, record_holder


def check_benchmark():
    H, k = 610809, 36
    J = H+1
    limit = ((4*3**k)-1) // 2**k
    require(limit == 8736657, "wrong strict core threshold")
    peak, record_holder = maximum_first_hit_odds(limit)
    require((peak, record_holder) == (256, 8400511), "wrong record")
    Q = 3**J
    lower_t = 2*(J-peak)
    require((1 << (lower_t+1+k)) >= 4*3**k*Q, "odd-budget contradiction failed")
    even_ceiling = ((limit+1)*Q).bit_length() - 1 - J - 2
    require(even_ceiling == 357322, "wrong even ceiling")
    require(2**(J+even_ceiling+2) <= (limit+1)*Q and lower_t-J > even_ceiling,
            "even-budget contradiction failed")
    print(f"Maximum first-hit odd count for c<={limit:,} is {peak}, first at "
          f"{record_holder:,}. Every proper visitor at H={H:,} to either "
          f"rise has at least a+{J+k+1:,} odds and {even_ceiling+1:,} evens.")


if __name__ == "__main__":
    check_positive_control()
    check_benchmark()

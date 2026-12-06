"""Finite checks for a depth-count bound and an H-dependent meeting test.

T(x) is x/2 on even numerators, (3*x+1)/2 on odd numerators.
Signed rational states in this file have odd denominators.

1. For u_d=-(3*9**d+29)/(24*9**d), a passing clock n has
   T**n(u_d)=1 with exactly 2*d+2 odd departures. Its depth is n-5.
   The denominator is exactly 3**(2*d+1). Clear it, allow one further
   odd step and test for 1. Each gap produces at most one passing depth.

2. Consecutive inputs satisfy u_d=9*u_(d+1)+1. The starts 32*x and
   32*x+3 reach x and 9*x+1 in five steps using zero and two odds.
   The binary valuation of u_d-u_e is v2(d-e) by LTE. Thus the fixed-
   shift coalescence estimate for shift 3 bounds the fraction of adjacent
   signed gaps missing counted equality by B by O(1/sqrt(B)). Conditioning
   on the five low bits costs at most a factor of 32. After coalescence
   both gaps have the same state and odd count minus twice the gap, so
   they share every subsequent passing clock. For depths <=L only gaps
   <=(L+3)/2 matter. At B=floor(log2 L) this partitions those gaps into
   O(L/sqrt(log L)) contiguous groups (bound a partial period by a whole
   period). Clocks below B add at most B depths. This is a count of
   distinct depths, not a density assertion about H.
   Analytic input: https://arxiv.org/abs/2611.39424

3. An optional quantitative hard-prefix check uses the class X_K=-44
   mod 2**B, a subfamily of H=57 mod 64. The target signed orbit reaches
   -1 with six even departures. No earlier signed arm can meet it:
   the first starts at -5, the second at -2/3 and all later ones
   start above -1/3. If bits following this prefix have independent odd
   probability p>1/2, put theta=(1-p)/p. For each gap d the process
   theta**(2*d+p_target-p_visitor) is a nonnegative martingale. Whether
   the next bits agree is determined before revealing the target bit,
   because both strides in the unread binary parameter are odd. Maximal
   inequality followed by the union bound controls the chance that any
   gap ever ties. The exact 51% example is checked below. For each fixed
   p>1/2 one can first truncate the geometric tail in d, then increase
   B. Every earlier signed orbit has infinitely many evens: an infinite
   tail of odd departures for an odd-denominator rational forces -1.
   Thus the same union bound can be made <1/2 for any such p.

   Typical biased words then give at least 2**((H_2(p)-o(1))*n) actual
   exponents H in [2**(n-1),2**n) missing the logarithmic catalogue test.
   Indeed each admissible n-bit parity word is a binary residue of X_K,
   and each such residue occurs twice in that dyadic H interval by LTE.
   Before the fixed prefix ends a balanced meeting would lift to a signed
   meeting; after it ends a positive grade prevents a balanced meeting.
   For this short horizon size bounds exclude the direct cutoff and Z.
   A meeting of normalized powers must also be balanced at equal clocks:
   clear denominators and compare remainders, each at most 8*3**t at
   clock t, against the two leading, high powers of 3. Therefore differing
   target/visitor clocks, including the seven-step offset from z to X_K,
   do not supply an extra hit. Letting p decrease to 1/2 gives a counting
   exponent of one. The independent-bit law here is a tool for counting
   residue classes and posits no randomness of a prescribed H.

4. A positive check at H=57 excludes all allowable earlier gaps through
   normalized clock 1957, then verifies the first balanced hit at 1958.
   This uses exact finite representatives. The actual X_K has vastly
   more bits. At ell=2 let r=v2(3**(h+2)+1111). The next odd input
   (3**(h+2)+1111)/2**r is at clock r-3 from X_K. A proposed deadline
   r-3+H**2 consequently allows a full H**2 steps beyond that input.

   Bugeaud, "Linear forms in two m-adic logarithms and applications to
   Diophantine problems", Theorem 2, doi:10.1023/A:1015825809661,
   implies r < 128*(ln(h)+2)**2+3 on this progression. Use modulus 8,
   bases 9 and -1111, exponents (h+2)/2 and 1, and g=1. Both bases are
   1 modulo 8 and are multiplicatively independent. One has b' < h and
   ln(h)+2 > 8*ln(8) for H>=57. The leading constant for v_2 is at
   most 3*27.4*ln(9)*ln(1111)/ln(8)**4 < 126, with a remainder of at
   most 2 on converting v_8 to v_2. This analytic estimate bounds the
   exit time; it does not assert a subsequent meeting.

   All finite calculations below require only standard Python 3.
"""

from fractions import Fraction
from math import log2


def require(ok, message):
    if not ok:
        raise ValueError(message)


def valuation_two(n):
    require(n != 0, "valuation of zero")
    return (n & -n).bit_length() - 1


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


class Blocks:
    """For input r+2**b*k the landing is end[r]+3**odds[r]*k."""
    def __init__(self, bits):
        self.bits = bits
        self.size = 1 << bits
        self.mask = self.size - 1
        self.records = []
        for r in range(self.size):
            x, p = r, 0
            for _ in range(bits):
                p += x % 2
                x = step(x)
            coefficient = 3**p
            remainder = self.size*x - coefficient*r
            self.records.append((p, coefficient, remainder, x))

    def replay(self, x, t):
        p = 0
        for _ in range(t//self.bits):
            odds, coef, _, end = self.records[x & self.mask]
            x = coef*(x >> self.bits) + end
            p += odds
        for _ in range(t%self.bits):
            p += x % 2
            x = step(x)
        return x, p


def passing_depths(limit, blocks):
    largest_gap = (limit + 3)//2
    max_power = 2*largest_gap + 1
    pow3 = [1]
    inv3 = [1]
    inv = pow(3, -1, blocks.size)
    for _ in range(max_power):
        pow3.append(3*pow3[-1])
        inv3.append((inv3[-1]*inv) & blocks.mask)

    depths = {}
    for d in range(5, largest_gap + 1):
        j = 2*d + 1
        n = -(pow3[j]+29)//8
        t = 0
        while j >= blocks.bits:
            rep = (n*inv3[j]) & blocks.mask
            odds, _, rem, _ = blocks.records[rep]
            j -= odds
            n = (n + rem*pow3[j]) >> blocks.bits
            t += blocks.bits
        while j > 0:
            if n % 2:
                j -= 1
                n = (n+pow3[j])//2
            else:
                n //= 2
            t += 1
        require(n > 0, "signed visitor did not clear to a positive integer")
        before = valuation_two(n)
        n = step(n >> before)
        after = valuation_two(n)
        if n >> after == 1:
            ell = t+before+1+after-5
            if 2 <= ell <= limit:
                depths.setdefault(ell, []).append(d)
    return depths


def even_count_for_reference(c, d, steps):
    den = 9**d
    n = -c-(den-1)//8
    while den > 1 and n % 3 == 0:
        n //= 3
        den //= 3
    evens = 0
    for _ in range(steps):
        if n % 2 == 0:
            n //= 2
            evens += 1
        elif den > 1:
            den //= 3
            n = (n+den)//2
        else:
            n = (3*n+1)//2
    return evens


def check_bias_bound():
    c, B, last = 44, 256, 72
    theta = Fraction(49, 51)
    residue = (pow(9, pow(3, 57, 256)+1, 8*256)-1)//8
    require(residue == (-c) % 256, "signed prefix leaves the prescribed H class")
    x, target_evens = -c, 0
    for _ in range(B):
        target_evens += int(x % 2 == 0)
        x = step(x)
    require(x == -1 and target_evens == 6, "wrong signed target")
    total = theta**(2*(last+1)-target_evens)/(1-theta**2)
    for d in range(1, last+1):
        g = 2*d+even_count_for_reference(c,d,B)-target_evens
        require(g > 0, "nonpositive grade at start of the biased suffix")
        total += theta**g
    require(total < Fraction(1, 6), "union bound too large")
    return float(total)


def normalized_hits(H, clock, blocks):
    """All d>=5 admissible for the catalogue at this clock."""
    K = 1+3**H
    modulus = 1 << clock
    high = (pow(9, K % modulus, 8*modulus)-1)//8
    _, p = blocks.replay(high, clock)
    largest = min((clock-p)//2, K-1)
    if largest < 5:
        return [], largest
    base = (pow(9, (K-largest) % modulus, 8*modulus)-1)//8
    v = base
    for _ in range(largest):
        v = 9*v+1
    target, target_p = blocks.replay(v, clock)
    require(target_p == p, "inconsistent target counts")
    hits = []
    for d in range(1, largest+1):
        v = (v-1)//9
        if d >= 5:
            end, q = blocks.replay(v, clock)
            if end == target and q == p+2*d:
                hits.append(d)
    return hits, largest


def main():
    blocks = Blocks(10)
    depths = passing_depths(4096, blocks)
    pairs = [(l, depths[l][0]) for l in sorted(depths)[:5]]
    require(len(depths) == 52 and pairs == [(31,7),(45,9),(67,17),(83,22),(97,26)],
            "one-step scan differs")
    print("Passing depths through 4096:", len(depths), "first pairs", pairs)
    print("Biased-prefix union bound:", check_bias_bound(), "< 1/6")
    print("Binary entropy at p=0.51:", -0.51*log2(0.51)-0.49*log2(0.49))
    H = 57
    h = 2+2*3**H
    require(valuation_two((pow(3,h+1,2**32)+29) % 2**32) == 10, "wrong ell")
    r = valuation_two((pow(3,h+2,2**32)+1111) % 2**32)
    before, _ = normalized_hits(H, 1957, blocks)
    landed, largest = normalized_hits(H, 1958, blocks)
    require(not before and 13 in landed, "H=57 clock mismatch")
    print(f"H=57, ell=2, r={r}. First balanced catalogue clock 1958; "
          f"gap 13, all possible gaps through {largest} checked.")


if __name__ == "__main__":
    main()


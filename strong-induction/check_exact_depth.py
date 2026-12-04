"""Exact replay for the positive exits, the all-shifts counterfamily, and W=5.

No power with a huge exponent need be materialized. Run without -O.
"""

from fractions import Fraction


def run(x, n):
    word = []
    for _ in range(n):
        odd = x.numerator % 2
        word.append("O" if odd else "E")
        if isinstance(x, Fraction):
            x = (3*x+1)/2 if odd else x/2
        else:
            x = (3*x+1)//2 if odd else x//2
    return x, "".join(word)


def order(n):
    assert n > 0
    return (n & -n).bit_length()-1


def exponent_residue(r, bits, target):
    """The least nonnegative exponent residue modulo 2^(3r+bits-2)."""
    h0 = 3*r
    modulus = 1 << (h0+bits)
    residue = ((target << h0)*pow(9**r, -1, modulus)-5) % modulus
    k = 3
    for b in range(4, h0+bits):
        if pow(3, k, 1 << (b+1)) != residue % (1 << (b+1)):
            k += 1 << (b-2)
    assert pow(3, k, modulus) == residue and k%4 == 3
    assert k < modulus//4
    assert ((pow(3, k, modulus)+5)*9**r >> h0) % (1 << bits) == target % (1 << bits)
    return k


def exits():
    assert run(-5, 9) == (-5, "OOEOOEOOE")
    assert run(-406, 9) == (-7, "EOEEEEOEE")
    rows = ((0, 15, 4, 2, "EOEE", "EEEO"),
            (1, 106, 8, 11, "OEEEOOEE", "OOEEEEEO"),
            (2, 396, 11, 47, "OOOEOEEEEEO", "OEEEOEOOOEE"))
    for remain, base, length, common, xword, yword in rows:
        assert xword.count("O") == yword.count("O") and order(base) == remain
        for v in (0, 1, 19, 213):
            W = base+(v << length)
            endpoint = common+v*3**xword.count("O")
            assert run(W-5, length) == (endpoint, xword)
            assert run(W-7, length) == (endpoint, yword)
        for r in range(3, 33):
            k = exponent_residue(r, length, base)
            modulus = 1 << (3*r+length)
            assert order(pow(3, k, modulus)+5) == 3*r+remain
    x = 3**395
    assert order(x+5) == 9 and (9**3*((x+5)//8**3))%16 == 15
    assert run(x, 13)[0] == run(3**399-1, 13)[0]


def anchor_shifts(r, C, W):
    """Direct rational replay of both words on the finite cylinder."""
    H = 3*r+C
    x0 = Fraction(W*8**r, 9**r)-5

    def path(x):
        q = 0
        yield x, q
        for _ in range(H):
            x, word = run(x, 1)
            q += word == "O"
            yield x, q

    high = list(path(x0))
    hits = []
    for d in range(-H, H+1):
        for t, ((x, p), (y, q)) in enumerate(zip(high, path(3**d*x0-1 if d >= 0
                                                            else x0/3**(-d)-1))):
            if x == y and p == q+d:
                hits.append((d,t))
                break
    return sorted(hits)


def five_all_shifts(r):
    """All zero-anchor shifts for this r, with no imposed clock cutoff.

    Strip the increasing powers of two in the affine numerator. The
    denominator cannot survive a missing odd departure, and after the last
    odd departure only zero itself can reach zero. The length is the first
    simultaneous clock at or beyond the high arm's first hit of zero.
    """
    assert r >= 3
    A = 5*(9**r-8**r)
    out = []
    for q in range(1, 2*r+2):
        remaining = A+3**q
        coefficient = 3**(q-1)
        previous = -1
        for index in range(q):
            bit = order(remaining)
            assert bit > previous
            remaining -= coefficient << bit
            if remaining <= 0:
                if remaining == 0 and index+1 == q:
                    out.append((2*r-q, max(3*r-1,bit+1)))
                break
            previous = bit
            coefficient //= 3
    return sorted(out)


def post_tests():
    assert run(-5*3**16-1, 90)[0] == -2
    assert run(-5*3**16-1, 90)[1].count("O") == 40
    assert run(Fraction(-157,81), 7) == (0, "OOEEOEO")
    assert five_all_shifts(3) == []
    for r in range(3, 41):
        hits = five_all_shifts(r)
        if r < 30:
            assert not hits
        if r == 30:
            assert hits == [(d,97) for d in range(16,22)]
        if r in (3,4,7,15,30,35):
            for C in (1,7,14):
                assert [hit for hit in hits if hit[1] <= 3*r+C] == anchor_shifts(r,C,5)
    # Each octal row has M^3(8u+i) = 3^q u + b. Both inequalities in the
    # proof are linear in u, so the small cases and their slopes suffice.
    for residue in range(8):
        base, word = run(-residue, 3)
        b, q = -base, word.count("O")
        for u in range(5):
            c = 8*u+residue
            end = 3**q*u+b
            assert run(-c,3) == (-end,word)
            if end > 1:
                assert 9*end >= 3**q*c
            if -run(-c,6)[0] not in (0,1,5,7,10):
                assert 243*end >= 28*3**q*c
        assert 9*3**q >= 8*3**q and 243*3**q >= 28*8*3**q
    for r in (7,8,12,22):
        for C in (1,4,12,24):
            assert anchor_shifts(r,C,3) == []
    for j in range(1,65):
        r = j+7
        k = exponent_residue(r,j+2,3)
        period = 1 << (3*r+j)
        k += period*max(252,2*(3*r+j))
        modulus = 1 << (3*r+j+2)
        representative = pow(3,k,modulus)+5
        assert order(representative) == 3*r and k >= max(252,2*(3*r+j))
        assert (9**r*(representative >> (3*r))) % (1 << (j+2)) == 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so all assertions run.")
    exits()
    post_tests()
    print("Verified all three exit words, the k=395 meeting and 90 exponent residues.")
    print("Verified the W=5 all-shift decision for r=3..40 and the six clock-97 shifts.")
    print("Checked the three-step inequalities, rational shadows and counterfamily j=1..64.")

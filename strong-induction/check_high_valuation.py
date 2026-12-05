"""Integer replay for the numerical high-valuation bridge and valuation one."""

from math import comb
from random import Random


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def run(x, length):
    word = []
    for _ in range(length):
        word.append("O" if x%2 else "E")
        x = step(x)
    return x, "".join(word)


def first(x, limit):
    for t in range(limit+1):
        if x == 1:
            return t
        x = step(x)
    raise ArithmeticError("First-hit certificate exceeded its limit.")


def high_test():
    assert run(2,5) == (1,"EOEOE") and run(20,5) == (2,"EEOEE")
    assert run(2,6) == (2,"EOEOEO") and run(20,6) == (1,"EEOEEE")
    for a in range(18,131):
        r = a//2
        eps = 1 if a%2 else 2
        for v in range(1,68,2):
            z = (1 << a)*v
            if z%3 != 2:
                continue
            assert z//4 < z and (z//4)%3 == 2
            assert run(9*(z//4)+2,a-2)[0] == 3**(r+1)*v+eps
            assert run(9*z+2,a)[0] == 3**(r+2)*v+eps
            t = 3**(r-(1 if a%2 else 2))*v
            rows = ((32*t+2,5),(64*t+2,6)) if a%2 else ((64*t+2,6),(96*t+2,5))
            current = 3**(r+1)*v+eps
            for u,clock in rows:
                assert u < z and u%3 == 2 and run(u,clock)[0] == current
                current = run(9*u+2,clock)[0]
            assert current == 3**(r+2)*v+eps
    firsts = [6,16,75,23,71,35,64,66,49]
    for k,t in enumerate(firsts,1):
        assert first(9*(1 << (2*k-1))+2,t) == t


def cutoff_test():
    for c,lo,lo_odds,hi,hi_odds in ((818,35,16,16,2),(114,21,9,10,0)):
        x,word = run(-c,lo)
        y,other = run(2-9*c,hi)
        assert x == y == -1 and word.count("O") == lo_odds and other.count("O") == hi_odds
    for t in range(1,64):
        S = (1 << 23)*t
        for A,c,s1,l1,s2,l2,divisor in ((4096,818,35,16,16,4,128),(256,114,21,9,10,2,16)):
            u = A*S-c
            assert run(u,s1)[0] == run(S//divisor-1,l1)[0]
            assert run(9*u+2,s2)[0] == run(S-1,l2)[0]
            if (S%3==1 and A==4096) or (S%3==2 and A==256):
                assert u%3 == 2 and u < 4096*S
    assert all(3**k <= 16384*(1 << (k+1)) for k in range(1,22))


def near_test():
    for d in range(4,81):
        for n in range(1,700,2):
            w = (1 << d)*n
            s = w-2
            if s%3:
                continue
            z = 4*s+2
            x = 9*s+5
            assert run(z,2)[0] == 3*s+2 and run(9*z+2,2)[0] == x
            if d>=11 and n!=1:
                assert 4096*(n+1) <= z
            if 3**(d-2)*n%4 == 3:
                Y = 3**(d-2)*n
                assert run(z,d+2)[0] == 3*Y-1
                assert run(3*Y-1,2)[0] == run(Y-1,2)[0]
            case = w%9
            ell,b,A,Q,N = {2:(0,0,0,0,d-3),8:(0,3,6,1,d+2),5:(1,1,2,0,d-2)}[case]
            if d < 4+3*ell or (case==8 and d<4):
                continue
            e = d-4-3*ell
            U,rem = divmod((1 << N)*n-(1 << b),3)
            assert rem == 0 and U%3 == 2 and 0<U<z
            assert run(U,N)[0] == n
            a = 3**(2+2*ell)*(1 << e)*n-1
            m = d-2-ell
            assert run(9*U+2,N)[0] == run(a,e)[0] == 3**m*n-1
            assert a%3 == 2 and 0<a<z
            assert run(x,4+3*ell)[0] == 9*a+2
    for h in range(1,65):
        q = 137 if h%2==0 else 139
        s = (q << h)-2
        assert s%3 == 0
        xp,yp=9*s+5,27*s+20
        left,right={xp},{yp}
        for _ in range(h):
            xp,yp=step(xp),step(yp)
            left.add(xp);right.add(yp)
        assert left.isdisjoint(right)
    for s in range(0,20000,3):
        if s%32 == 0:
            assert run(9*s+5,5)[0] == run(27*s+20,5)[0]
        if (s+2)%16 == 0 and s%27 in (6,24):
            w=(16*s+3)//9
            u=w if s%27==6 else 2*w
            assert u%3==2 and u<4*s+2 and run(w,2)[0]==4*s+2
            assert run(9*u+2, 8 if s%27==6 else 9)[0]==run(9*s+5,4)[0]


def bounded_test():
    # The uniform switch takes the quotient at ten bits, even if it is even.
    for n in range(2,2001,3):
        s = 1024*n-2
        t = n//3
        assert n==2 or 4096*(2*t+2) <= 4*s+2
        assert step(2*t+1)==n
        b,N,A,e,c = {2:(1,8,648*n-1,3,7),5:(3,12,576*n-1,6,4),
                     8:(0,7,576*n-1,6,4)}[n%9]
        U,rem = divmod((1 << N)*n-(1 << b),3)
        assert rem==0 and U%3==A%3==2 and max(U,A)<4*s+2
        assert run(U,N)[0] == n and run(9*U+2,N)[0] == run(A,e)[0]
        assert run(9*s+5,c)[0] == 9*A+2
    for t in range(1,14):
        counts = [0]*(t+1)
        for s in range(1 << t):
            counts[run(9*s+5,t)[1].count("O")] += 1
        assert counts == [comb(t,p) for p in range(t+1)]
    assert (1 << 16)*27**100 <= 32**100 and (1 << 16)*3**100 <= 4**100
    rng = Random(731)
    for j in range(100,129):
        t = 5*j
        for _ in range(6):
            s = (1 << t)+rng.getrandbits(t)
            s += (-s)%3
            v, word = run(9*s+5,t)
            assert word.count("O")>3*j or 4096*(v+1)<=4*s+2
    # A residual progression on which the bounded target test never starts
    # a descent. This is not a counterexample to convergence.
    for D in range(7,200,6):
        s = ((1 << D)-2)//3
        t = 5*((s.bit_length()-1)//5)
        v, word = run(9*s+5,t)
        assert s%3==0 and (s+2)%8==4 and word=="O"*t
        assert 4096*(v+1)>4*s+2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate assertions are active.")
    high_test()
    cutoff_test()
    near_test()
    bounded_test()
    print("Verified both lift rows, valuations 18..130 and the nine small pure witnesses.")
    print("Verified the two signed cutoff templates, 63 positive lifts each, and all short-run bounds.")
    print("Checked exact depths 4..80 and odd cores 1..699, plus independent-clock misses at H=1..64.")
    print("Checked the full 1024 cylinder for quotients through 2000 and the bounded parity test.")

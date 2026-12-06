"""Independent exact checks for the high-run reduction and its second descent.

Run with Python 3. An optional filename runs the same checks alongside an
identification of the supplied high_rise_tripling.py by SHA-256.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path


SEEDS={409:(34,16,15,3),273:(35,17,16,4),57:(20,9,9,1),43:(7,1,26,12)}

def T(n):
    return n//2 if n%2==0 else (3*n+1)//2

def require(ok,claim):
    if not ok:raise ValueError(claim)

def state(x,d):
    for _ in range(d):x=T(x)
    return x

def trace(a):
    x=-a;word=[];seen=set()
    while x!=-1:
        require(x not in seen,"signed orbit repeats")
        seen.add(x)
        word.append("O" if x%2 else "E")
        x=T(x)
    return "".join(word)

def compose(word):
    """Integer numerator of the entire affine map (A*x+C)/D."""
    A,C,D=1,0,1
    for op in word:
        if op=="O":A,C=3*A,3*C+D
        D*=2
    return A,C,D

def signed_checks():
    for a,wanted in SEEDS.items():
        low,high=trace(a),trace(3*a)
        require((len(low),low.count("O"),len(high),high.count("O"))==wanted,"trace length/count")
        for start,word in ((a,low),(3*a,high)):
            A,C,D=compose(word)
            require(A==3**word.count("O") and C-A*start==-D,"signed endpoint")
            # The positive base representative must have the same departures.
            x=D-start
            for op in word:
                require(x>0 and (x%2==1)==(op=="O"),"positive representative")
                x=T(x)
            require(x==A-1,"positive landing")
        print(a,low,high)

def decomp(q):
    X=3*q+1
    power=X&-X
    return power.bit_length()-1,X//power

def rank(q):
    h,u=decomp(q)
    return 3**h*u

def instance(h,u):
    X=(1<<h)*u;q=(X-1)//3
    require(q%6==1 and decomp(q)==(h,u),"eligible input")
    phase=(3**h*u)%4
    U=lambda j:(1<<j)*u-1
    q0=(q-21)//64
    require(q==64*q0+21 and q0%6==1 and 3*q0==U(h-6),"q0")
    require(state(q,h)==state(q0,h-6)==u and 729*rank(q0)==rank(q),"q0 clock/rank")
    def adjacent(k):
        require(3**k*u%4==3,"wrong adjacent phase")
        require(state(U(k),k+2)==state(U(k+1),k+3),"adjacent meeting")
    def switch(j,a,R=None):
        L,p,Lp,pp=SEEDS[a]
        E,F=L-p,Lp-pp
        N=j+E
        require(max(L,Lp)<=N,"insufficient parity depth")
        c=(1<<N)*u-a
        require(c%6==1 and (R is None or rank(c)<R),"new license")
        require(state(c,L)==state(U(j),p),"lower landing")
        require(state(3*c,Lp)==state(U(N-F+1),pp+1),"upper landing")
        return c,N-F+1
    if h>=25:
        a,d=(409,h-7) if phase==1 else (273,h-6)
        b,upper=switch(d,a,rank(q))
        require(b==(6144*q+1639 if phase==1 else 12288*q+3823),"image")
        require(b%12==7 and b>q and rank(b)<18432*X<rank(q),"order")
        if phase==1:adjacent(h-7)
        else:adjacent(h)
        t=(b-7)//12
        require(state(b,2)==27*t+17 and state(3*b,2)==27*t+16,"neighbor pair")
        if phase==3:
            adjacent(h-6)
            D,j=switch(h-5,43,rank(b))
            require(j==h-12 and D==2*X-43 and decomp(D)[0]==7 and rank(D)<103*X,"back step")
            adjacent(h-12)
    if h>=16 and phase==1:
        c,j=switch(h-7,57,288*X)
        require(c==16*X-57 and j==h-3,"first four-level switch")
        w=U(h-3)
        require(w%6==1 and w<q and rank(w)<X,"downward license")
        require(state(3*w,3)==state(U(h-4),2),"downward meeting")
        adjacent(h-5)
        c,j=switch(h-5,57,288*X)
        require(c==64*X-57 and j==h-1,"last four-level switch")
        adjacent(h-1)
    if h>=20 and phase==3:
        q00=(q0-21)//64
        require(q00%6==1 and 3*q00==U(h-12) and state(q00,h-12)==u,"second six-back")
        require(rank(q00)*729==rank(q0) and 1152*X<rank(q),"lower crest")
        adjacent(h-12)
        for k in (0,4,8):
            c,j=switch(h+k-11,57,1152*X)
            require(j==h+k-7 and c==(1<<k)*X-57,"four-level switch")
        adjacent(h)
    if phase==1 and q%9==1:
        c=(4*q-1)//3
        require(c%6==1 and c>q and decomp(c)==(2,q) and rank(c)==9*q,"companion cofactor")
        require(state(c,2)==q and state(3*c,4)==state(U(h-1),1),"companion meetings")
        require(sum(state(3*c,i)%2 for i in range(4))==2,"companion upper odd count")
        adjacent(h-1)
    return phase

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("attachment",type=Path,nargs="?")
    arg=parser.parse_args()
    if arg.attachment:
        digest=sha256(arg.attachment.read_bytes()).hexdigest()
        require(digest=="bee90d573d1357d1e448e640ced3d9cc839f813e8c0a2a165122e7b996d98afa","different attachment")
        print("Input SHA-256",digest)
    signed_checks()
    require(18432*(1<<25)<3**25 and 1152*(1<<20)<3**20 and 288*(1<<16)<3**16,
            "rank comparison base cases")
    counts={1:0,3:0}
    for h in range(16,129):
        for u in range(1,300,2):
            if (1<<h)*u%9==4:counts[instance(h,u)]+=1
    print("Eligible cases for 16<=h<=128 and odd u<300",counts)
    for H in range(3,9):
        h=2+2*3**H
        require(instance(h,1)==1,"Mersenne phase")
    print("Direct Mersenne replays for 3<=H<=8.")

if __name__=="__main__":main()

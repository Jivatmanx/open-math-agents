"""Replay the supplied escape and the bounded Mersenne descent.

Uses Python's standard library. An optional argument is the original
sharp_unit_escape_height.py; --unit-data also replays the 298 preceding words.
All arithmetic used to check equality, caps and clocks is integral.
"""
from argparse import ArgumentParser
import ast
from collections import deque
from pathlib import Path
import json
from hashlib import sha256

from fractions import Fraction
from math import lcm


A=151620168495089658047234047
D=2**112*3**80
PEAK=5981155967654032703852088554516
PEAK_DELTA=(D//2**83)*3**62
SOURCE=129945954692953522238378899
SOURCE_DELTA=(D//2**108)*3**68
WORD=("DDDDDDDIIDIDDDDDIDIDDDIDDIIIDIIDIIIIIDIIIIIDII"
      "IIIDDDIIIIIDIDIDIDDIIIDIIIIDIIIIDDIIIIDIIDIIDI"
      "IDIIDIIDIIDIIDIIDIICOHOHHHHIIII")

def require(ok,message):
    if not ok:raise ValueError(message)


def lines(m,r,word):
    moves={"D":(2,0,1),"H":(1,0,2),"O":(3,1,2),"I":(2,-1,3),"C":(3,0,1)}
    A,C,D0=1,0,1
    for letter in word:
        a,c,d=moves[letter]
        A,C,D0=a*A,a*C+c*D0,d*D0
    x,p=divmod(D0*r-C,A);v,q=divmod(D0*m,A)
    require(p==q==0,"nonintegral source")
    result=[(x,v)]
    for letter in word:
        if letter in ("O","H"):require(x%2==int(letter=="O") and v%2==0,"ordinary parity")
        if letter=="I":require(x%3==2 and v%3==0,"inverse odd step")
        if letter=="C":require(x%6==1 and v%6==0,"cofactor eligibility")
        a,c,d=moves[letter]
        x,p=divmod(a*x+c,d);v,q=divmod(a*v,d)
        require(p==q==0,"nonintegral forward edge")
        result.append((x,v))
    require(result[-1]==(r,m),"incorrect affine endpoint")
    return result


def unit_rows(path):
    rows=json.loads(path.read_text(encoding="utf8"))["input"]
    holes=[(1296,511),(3888,2239)]
    bins=[(m,r) for m,r,_ in rows]+holes
    period=lcm(*(m for m,r in bins))
    cover=bytearray(period)
    for m,r in bins:
        require(2<=r<=m+1 and r%3 and m%3==0,"unit row")
        for x in range(r%m,period,m):
            require(cover[x]==0,"overlap");cover[x]=1
    require(all(bool(ok)==(x%3!=0) for x,ok in enumerate(cover)),"uncovered unit")
    cost=Fraction(0);height=Fraction(0)
    for m,r,word in rows:
        vs=lines(m,r,word)
        a,b=vs[0]
        require(0<a<r and 0<b<=m and a%3 and b%3==0,"smaller unit")
        for i,(x,v) in enumerate(vs):
            require(x>0 and v>0,"nonpositive state")
            ratio=max(Fraction(x,r),Fraction(v,m))
            height=max(height,ratio)
            if i<len(word) and word[i]=="C":cost=max(cost,ratio)
    require((len(rows),period,cost,height)==(298,139968,Fraction(2719,95),Fraction(242756,295)),"wrong bounds")
    print("Unit rows, period, cofactor and height bounds:",len(rows),period,cost,height)


def T(n):
    return n//2 if n%2==0 else (3*n+1)//2


def path(x,t):
    xs=[x]
    for _ in range(t):xs.append(T(xs[-1]))
    return xs


def attachment(file=None):
    if file:
        assigns={z.targets[0].id:z.value for z in ast.parse(file.read_bytes()).body
                 if isinstance(z,ast.Assign) and len(z.targets)==1 and isinstance(z.targets[0],ast.Name)}
        require(ast.literal_eval(assigns["WORD"])==WORD,"different escape word")
        require(ast.literal_eval(assigns["A"])==A,"different base")
        digest=sha256(file.read_bytes()).hexdigest()
        require(digest=="6dfc848a8e6529c0417c4dfdcc99e847568867fc168310109ba7192ee24c6760","different attachment bytes")
        print("attachment SHA-256",digest)
    # Recover the affine source by forward rational composition, and replay
    # the word with both intercept and slope. This is independent of the input's
    # reverse reconstruction.
    states=lines(D,A,WORD)
    require(states[0]==(SOURCE,SOURCE_DELTA) and states[-1]==(A,D),"endpoints")
    require([(v,d) for letter,(v,d) in zip(WORD,states) if letter=="C"]==[(24*A+19,24*D)],"gate")
    require(states[25]==(PEAK,PEAK_DELTA),"peak")
    require(all(0<v<=PEAK and 0<d<=PEAK_DELTA for v,d in states),"route height")
    require(36*SOURCE+31<=32*A and 36*SOURCE_DELTA<=32*D and SOURCE%3 and SOURCE_DELTA%3==0,
            "unrooted source")
    require(1297*SOURCE<=PEAK and 1297*SOURCE_DELTA<=PEAK_DELTA,"source route height")
    require(39448*A<PEAK<39449*A and 39448*D<=PEAK_DELTA<=39449*D,"relative height")
    require(WORD.index("C")==111 and set(WORD[:111])=={"D","I"},"ordinary arm")
    steps=path(24*A+19,111)
    require(steps[-1]==SOURCE and steps[86]==PEAK and sum(x%2 for x in steps[:-1])==67,"seed clocks")
    # Identify labels by both integer evaluations at parameters 0 and 1.
    # The coefficient checks make each boundary inequality valid at every lift.
    def incoming(x):
        edges={"double":2*x,"next":T(x)}
        if x%3==2:edges["odd inverse"]=(2*x-1)//3
        if x%18==3:edges["reverse triple"]=x//3
        return edges
    visited={(A,A+D)}
    todo=deque(visited)
    while todo:
        v,z=todo.popleft()
        require((z-v)%18==0,"changing guards")
        e0,e1=incoming(v),incoming(z)
        require(e0.keys()==e1.keys(),"different guards")
        for op,w in e0.items():
            w1=e1[op]; delta=w1-w
            if w>=PEAK and delta>=PEAK_DELTA:continue
            if op=="reverse triple" and w>=36*A+31 and delta>=36*D:continue
            require(A<=w<PEAK and D<=delta<=PEAK_DELTA,"unstable cut")
            if (w,w1) not in visited:visited.add((w,w1));todo.append((w,w1))
    require(len(visited)==177232,"different cut")
    print("Escape: 123 edges; 111 shortcuts from b to the source; 177232 affine cut labels.")


def ordinary_meeting(a,b,i,j,B):
    left,right=path(a,i),path(b,j)
    require(left[-1]==right[-1] and max(max(left),max(right))<=B,"incorrect in-box meeting")


def verify_switch(n,e,q):
    B=3**e-1
    bh=24*n+19
    require(bh%6==1 and bh<q,"common license")
    ordinary_meeting(3*bh,n,7,4,B)
    h=((n+1)&-(n+1)).bit_length()-1
    u=(n+1)>>h
    r=(h+3)//3
    require(path(bh,3*r)[-1]==9**r*(bh+5)//8**r-5,"signed initial segment")
    U=lambda k:2**k*u-1
    require(h>=4 and 0<u<n and u%3 and U(h)==n,"lower unit")
    require(h+7<=e,"global clock")
    hard=(3**h*u)%4==3
    if not hard:
        s=T(U(h-1))
        require(0<s<n and s%3,"source of even phase")
        ordinary_meeting(U(h),U(h-1),h+2,h+1,B)
        return False
    a=U(h+5)//3
    require(3*a==U(h+5) and a%6==1 and a<q,"top cofactor")
    require(path(a,h+5)[-1]==u and max(path(a,h+5))<=B,"top cofactor lower arm")
    for d in (h+5,h+3,h+1):
        ordinary_meeting(U(d),U(d-1),d+2,d+1,B)
        if d!=h+1:
            c=U(d-1)
            require(c%6==1 and c<q,"descending cofactor")
            ordinary_meeting(3*c,U(d-2),3,2,B)
    return True


def tests():
    # All smaller unit arms are replayed at H=2, including unequal clocks.
    q=(2**20-1)//3;R=(q+127)//128
    candidates=[n for n in range(2,4*R-2) if (n%1296==511 or n%3888==2239) and 36*n+31>=q]
    require(candidates==[10015,10879],"wrong H=2 candidates")
    for n in candidates:
        b=24*n+19; upp=set(path(b,20))
        require(all(upp.isdisjoint(path(s,20)) for s in range(1,n) if s%3),"early ordinary contact")
        trace=path(b,35)
        t=next(i for i,x in enumerate(trace) if x<n)
        require(trace[t]%3 and max(trace[:t+1])<3**20,"longer ordinary descent")
        print("H=2, n,b, first direct descent clock and value:",n,b,t,trace[t])
    hits=[0,0]
    for h in range(4,51):
        for u in range(1,420,2):
            n=(1<<h)*u-1
            if n%9!=7:continue
            # Choose the least obstruction-family e admitting this n.
            e=20
            while 32*n+53>(2**e-1)//3:e=3*e-4
            q=(2**e-1)//3
            hits[verify_switch(n,e,q)]+=1
    print("General meeting replay on 4<=h<=50 and odd u<420 with n=7 mod 9:",hits)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("checker",nargs="?",type=Path)
    ap.add_argument("--unit-data",type=Path)
    ar=ap.parse_args()
    if ar.unit_data:unit_rows(ar.unit_data)
    attachment(ar.checker)
    tests()

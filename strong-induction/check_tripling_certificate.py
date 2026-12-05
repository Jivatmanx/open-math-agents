"""Independent affine audit of valuation_one_certificate.py, with descent tests.

Pass the attached Python file as the first argument to check its SHA-256 and
read only its literal route list. With no argument the checker reads the same
words from the companion Lean file. It never imports the supplied verifier.
"""

import ast
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import sys

EXPECTED_SHA = "8a4a1b5d310be132a7439b203069e1f51c5505fa57f0a8d687155c6e4d0ee33e"
MOD = 432
MAPS = {"D":(F(2),F(0)), "H":(F(1,2),F(0)), "O":(F(3,2),F(1,2)),
        "I":(F(2,3),F(-1,3)), "C":(F(3),F(0))}


def words(path):
    path=Path(path)
    if path.suffix==".lean":
        # Portable replay of the published row words when the original user
        # attachment is unavailable. Pass the .py source to audit its hash.
        raw=path.read_text(encoding="utf-8").split("private def listed",1)[1].split("def word",1)[0]
        blocks=[(word,[int(n) for n in numbers.split("|")]) for numbers,word in
                re.findall(r'^  \| ([\d |]+) => "([DHOIC]+)"$',raw,re.M)]
    else:
        text = path.read_bytes()
        assert sha256(text).hexdigest() == EXPECTED_SHA
        data = ast.parse(text)
        assignments = [ast.literal_eval(stmt.value) for stmt in data.body if isinstance(stmt, ast.Assign)
                       and any(isinstance(t,ast.Name) and t.id=="EXTRA_ROUTES" for t in stmt.targets)]
        assert len(assignments)==1
        blocks=assignments[0]
    routes = {}
    for r in range(2,434):
        if r%2==0:
            routes[r]="D"
        elif r%4==1:
            routes[r]="DI"
        elif r%3==2:
            routes[r]="O"
    ordinary = len(routes)
    for word,rr in blocks:
        assert word and set(word)<=MAPS.keys()
        for r in rr:
            assert 2<=r<=433 and r not in routes
            routes[r]=word
    assert set(routes)==set(range(2,434))
    return routes,ordinary


def scalar(x,c):
    if c=="D": return 2*x
    if c=="H":
        assert x%2==0
        return x//2
    if c=="O":
        assert x%2==1
        return (3*x+1)//2
    if c=="I":
        assert x%3==2
        y=(2*x-1)//3
        assert y%2==1 and (3*y+1)//2==x
        return y
    assert c=="C" and x%6==1
    return 3*x


def audit(path):
    routes, ordinary = words(path)
    rows={}
    max_q=(F(0),0,0)
    max_v=(F(0),0,0)
    charges=total=0
    for r,word in sorted(routes.items()):
        A,B=F(1),F(0)
        for c in word:
            scale,shift=MAPS[c]
            A,B=scale*A,scale*B+shift
        base, slope = (r-B)/A, F(MOD)/A
        assert base.denominator==slope.denominator==1
        a,b=int(base),int(slope)
        assert 1<=a<r and 1<=b<=MOD
        history=[(a,b)]
        for index,c in enumerate(word,1):
            if c=="C":
                charges+=1
                assert a%6==1 and b%6==0
                max_q=max(max_q,(max(F(a,r),F(b,MOD)),r,index))
            # The branch condition is a single congruence. Testing at t=0,1
            # proves it for the entire affine line. Each move is affine there.
            A0,A1=scalar(a,c),scalar(a+b,c)
            a,b=A0,A1-A0
            assert a>0 and b>0
            max_v=max(max_v,(max(F(a,r),F(b,MOD)),r,index))
            history.append((a,b))
        total+=len(word)
        assert (a,b)==(r,MOD)
        rows[r]=(word,history)
    assert max_q[0]==F(9031,79) and max_v[0]==F(115748,79)
    assert max_q[0]<=128 and max_v[0]<=4096
    return rows,dict(ordinary=ordinary, extra=432-ordinary,total=total,charges=charges,
                     charged_rows=sum("C" in w for w in routes.values()),
                     max_q=max_q,max_v=max_v,longest=max(map(len,routes.values())))


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def run(x,clock):
    p=0
    for _ in range(clock):
        p+=x%2
        x=T(x)
    return x,p


def first_cutoff(start,q,cap):
    for a in range(cap+1):
        if start==1 or 128*start<q:
            return a,start
        start=T(start)
    raise ArithmeticError("No certified endpoint within the replay cap")


def mersennes(rows,limit=256):
    longest=(0,0,0)
    for j in range(1,limit+1):
        e=6*j+2
        S=1<<e
        M=S-1
        q=M//3
        assert q%6==1 and T(q)==(1<<(e-1))
        r=(M-2)%432+2
        word,history=rows[r]
        t=(M-r)//432
        assert word=="C" and history[0][0]+t*history[0][1]==q
        a,end=first_cutoff(M,q,64*e+5000)
        assert run(M,a)[0]==end and (end==1 or 128*end<q)
        longest=max(longest,(a,j,end.bit_length()))
    return longest


def switched(j):
    e=6*j+2; S=1<<e; q=(S-1)//3
    v,rem=divmod(8*S-5,3**8)
    assert rem==0 and v%9==5 and 128*v<q
    b,rem=divmod(512*v-1,3)
    assert rem==0 and b%6==1 and 0<b<q
    assert run(b,9)[0]==v
    assert run(3*b,9)==(16*T(S-1),9)
    assert run(3*b,13)[0]==T(S-1)


def obstacles():
    # Entire small-source library is checked only when it is small; the
    # all-H proof in the text uses congruences and affine bounds.
    for H in (1,2):
        e=2+2*3**H; M=(1<<e)-1
        high={run(M,a)[0] for a in range(H+1)}
        for y in range(1,M):
            assert all(run(y,b)[0] not in high for b in range(H+1))
    for H in range(1,101):
        e=2+2*3**H
        assert e%6==2 and e>3*H
        assert pow(2,e,3**(H+1))==4%3**(H+1)


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be active.")
    original=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("CollatzTriplingCertificate.lean")
    data,stats=audit(original)
    print(stats)
    print("Mersenne cutoff replay, maximum (time, j, endpoint bits):",mersennes(data))
    assert pow(2,6*3324+5,3**10)==5+5*3**8 and pow(2,6*6561,3**10)==1
    for j in (3324,9885,16446): switched(j)
    obstacles()

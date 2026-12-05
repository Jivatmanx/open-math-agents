"""Reproduce the H=90 pointwise certificate with two exact low representatives.

No earlier score catalogue is constructed. A SHA-256 is printed only to
identify the common integer; equality is tested directly on Python integers.
"""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import json

from unit32_h90 import arith


K=3**90+1
GAP=2083
CLOCK=50209895

@lru_cache(maxsize=1)
def short_words():
    words=[]
    for r in range(1<<15):
        x,p=r,0
        for _ in range(15):
            odd=x%2
            x=(3*x+1)//2 if odd else x//2
            p+=odd
        words.append((3**p,x,p))
    return words

@lru_cache(maxsize=160)
def ones(t):return (1<<t)-1

def block(x,t):
    # x is the least residue modulo 2^t. The two sub-blocks use a 1:2 split.
    if t<450:
        words=short_words()
        p=0
        for _ in range(t//15):
            a,b,o=words[x&32767]
            x=a*(x>>15)+b
            p+=o
        for _ in range(t%15):
            s=x%2
            x=(3*x+1)//2 if s else x//2
            p+=s
        return x,p
    k=15*(t//45)
    y,p=block(x&ones(k),k)
    y+=arith.mul(x>>k,arith.three(p))
    z,o=block(y&ones(t-k),t-k)
    return z+arith.mul(y>>(t-k),arith.three(o)),p+o

def run(x,t):
    y,p=block(x&ones(t),t)
    return y+arith.mul(x>>t,arith.three(p)),p

def digest(n):
    return sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()

def pair(t):
    r=arith.normalized(K-GAP,t)
    f=9**GAP
    return arith.mul(f,r)+(f-1)//8,r

def certify(t):
    x,y=pair(t)
    a,p=run(x,t-1);b,o=run(y,t-1)
    different=a!=b
    parents=(a%2,b%2)
    p+=parents[0];o+=parents[1]
    a=(3*a+1)//2 if parents[0] else a//2
    b=(3*b+1)//2 if parents[1] else b//2
    if a!=b or o!=p+2*GAP:
        raise ArithmeticError(("no balanced contact",t,p,o,a==b))
    if t==CLOCK and (not different or parents!=(1,0) or (p,o)!=(25104697,25108863)):
        raise ArithmeticError("first-contact certificate differs")
    return {"H":90,"K":K,"j":K-GAP,"gap":GAP,"clock":t,
            "target_odds":p,"earlier_odds":o,"even_bound":(t-p)//2,
            "distinct_predecessors":different,"last_departures":parents,
            "common_representative_bits":a.bit_length(),"common_representative_sha256":digest(a)}

def first(t):
    x,y=pair(t)
    at=op=oq=0
    remain=t
    while remain>1:
        s=remain//2
        a,p=run(x,s);b,o=run(y,s)
        if a==b and op+p+2*GAP==oq+o:
            remain=s
        else:
            x,y=a,b
            at+=s;op+=p;oq+=o;remain-=s
    assert x!=y and ((x%2)!=(y%2))
    a,p=run(x,1);b,o=run(y,1)
    assert a==b and op+p+2*GAP==oq+o
    return at+1,op+p,oq+o,x%2,y%2

if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--clock",type=int,default=CLOCK)
    ap.add_argument("--first",action="store_true")
    a=ap.parse_args()
    if a.clock<1:ap.error("the clock must be positive")
    tm=monotonic()
    if a.first:
        print("first clock, odd counts, final departure parities:",first(a.clock),flush=True)
    else:
        print(json.dumps(certify(a.clock)),flush=True)
    print("seconds",round(monotonic()-tm,2),flush=True)

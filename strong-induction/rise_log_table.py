"""Certified top binary digits of three families of ternary discrete logarithms.

The modulus for exponents of 4 is Q=3**P. The tables approximate
F_i(a)=-log(1-2**i*(3/2)**a)/log(4) modulo Q, for i=1,2,-1.
Each returned t represents a circular interval [t,t+error] / 2**B.
The exact value means the least ternary residue divided by Q.
"""
from array import array
from functools import lru_cache
import hashlib, math, time

from rise_ternary_exact import Integer, reciprocal, safety, exact_F


def v_p(x,p):
    if x==0:raise ValueError('valuation of zero')
    v=0
    while x%p==0:
        x//=p;v+=1
    return v


def factors(n):
    sp=array('I',range(n+1))
    for p in range(2,math.isqrt(n)+1):
        if sp[p]==p:
            for j in range(p*p,n+1,p):
                if sp[j]==j:sp[j]=p
    return sp


def divisors(x,sp):
    ds=[1]
    while x>1:
        p=sp[x];q=1;original=len(ds)
        while x%p==0:
            x//=p;q*=p
            ds.extend(ds[j]*q for j in range(original))
    return ds


def stream(P,begin,B=128,verbose=False):
    g=safety(P);maximum=P+g;E=3**g;Q=Integer(3)**P;M=Q*E
    nbits=M.bit_length();limit=(1<<B)-1
    C=reciprocal(P+g)
    x=(C+(M if int(C%2) else 0))//2
    outputs=[[0]*(P+1) for _ in range(3)]
    sp=factors(maximum);kcap=maximum//begin
    low_extra=kcap.bit_length()+1
    fullmask=(1<<(kcap+low_extra))-1
    modulus_inverse=pow(int(M&fullmask),-1,fullmask+1)
    constants=[None]
    for k in range(1,kcap+1):
        # k=3^v*unit. inv chooses a multiple of M making the
        # residue divisible by k; e and invodd also clear 2^k.
        v=v_p(k,3);t=3**v;unit=k//t
        inv=0 if unit==1 else (-pow(pow(3,P+g-v,unit),-1,unit))%unit
        e=v_p(unit,2);mask2=(1<<k)-1
        invodd=pow(unit>>e,-1,mask2+1)
        constants.append((v,t,unit,inv,e,mask2,invodd))

    @lru_cache(maxsize=2048)
    def topden(b):return (M>>(nbits-b-4))+1

    start=time.monotonic();num=0
    for j in range(1,maximum+1):
        if j>=begin:
            ds=[k for k in divisors(j,sp) if j//k>=begin and j//k<=P and
                j-1-constants[k][0]<P]
            if ds:
                maxk=max(ds);b=B+2*maxk+E.bit_length()+3
                if b+4>=nbits:
                    top=int((x<<b)//M)
                else:
                    numtop=x>>(nbits-b-4)
                    top=int((numtop<<b)//topden(b))
                z=top*E;lowmask=(1<<(maxk+low_extra))-1
                lowratio=(int(x&lowmask)*(modulus_inverse&lowmask))&lowmask
                xmod=int(x%j)
                for k in ds:
                    a=j//k
                    v,t,unit,inv,e,mask2,invodd=constants[k]
                    m0=((xmod//t)*inv)%unit
                    # x*inverse(M)+m0 vanishes modulo 2^e. Choose m1
                    # so x+(m0+unit*m1)*M vanishes modulo k*2^k.
                    m1=(-((lowratio+m0)>>e)*invodd)&mask2
                    mc=m0*E
                    for idx,i in enumerate((1,2)):
                        sh=B+i*k
                        part=((mc<<sh)+(z>>(b-sh)))//k
                        outputs[idx][a]=(outputs[idx][a]+part)&limit
                    mc=(m0+unit*m1)*E
                    part=(((mc<<B)+(z>>(b-B)))>>k)//k
                    outputs[2][a]=(outputs[2][a]+part)&limit
                num+=len(ds)
        if j<maximum:
            x=3*x
            if int(x%2):x+=M
            x>>=1
            if x>=M:x-=M
        if verbose and j%32768==0:
            print('trit index',j,'of',maximum,'terms',num,'seconds',round(time.monotonic()-start,1),flush=True)
    return outputs,num


def contains(top,err,exact,Q,B):
    return (((exact<<B)-top*Q)%(Q<<B))<=err*Q


def write_table(path,data,B):
    width=B//8
    raw=b''.join(v.to_bytes(width,'little') for table in data for v in table)
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def read_table(path,P,B):
    width=B//8;raw=path.read_bytes();size=(P+1)*width
    assert len(raw)==3*size
    return [[int.from_bytes(raw[base+i:base+i+width],'little') for i in range(0,size,width)]
            for base in (0,size,2*size)]


def small_values(P,begin):
    C=reciprocal(P)
    return [[0]+[exact_F(i,a,P,C) for a in range(1,begin)] for i in (1,2,-1)]


def save_small(path,table,P):
    width=((3**P).bit_length()+7)//8
    raw=b''.join(x.to_bytes(width,'little') for row in table for x in row)
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def read_small(path,P,begin):
    width=((3**P).bit_length()+7)//8;raw=path.read_bytes();stride=begin*width
    assert len(raw)==3*stride
    return [[int.from_bytes(raw[base+i:base+i+width],'little') for i in range(0,stride,width)]
            for base in (0,stride,2*stride)]

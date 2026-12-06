"""Test initial runs followed by an ordinary mixed suffix into the H=610809 rise.

At the attachment point W test O^s E^d and O^s E O^l E^d with unbounded
nonnegative clocks (positive displayed odd runs). Any fixed preceding inverse
extension of the suffix is applied algebraically to W. A successful arithmetic
row still needs its exact valuations, cofactor size, and a rooted lower arm.
"""
from argparse import ArgumentParser
from bisect import bisect_left,bisect_right
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json

from check_mixed_visitors import require, profile
from rise_ternary_exact import Integer,reciprocal,_series_over_three,exact_F,safety
from rise_log_table import read_table,read_small,stream,small_values,write_table,save_small
from check_rise_visitors import ternary_log4,lifted_F,circular_keys


H=610809
J=H+1


def unit_log_over_three(x,P):
    """Compute log(x)/3 mod 3^P by splitting into increasingly close rationals."""
    Q=Integer(3)**P
    x=Integer(x)%(3*Q)
    require(x%3==1,'3-adic log domain')
    level=1;old=Integer(1);total=Integer(0)
    while level<P+1:
        n=min(2*level,P+1)
        new=x%(Integer(3)**n)
        if new!=old:
            total-=_series_over_three(old-new,old,level,P)
        old=new;level=n
    return total%Q


def direct_log(x,P):
    return int(-unit_log_over_three(x,P)*reciprocal(P)%(Integer(3)**P))


@lru_cache(maxsize=20)
def U_mod(precision):
    """U=(4^(3^H)-1)/3^(H+1), including the quadratic correction when needed."""
    require(precision<=2*J-1,'increase exp precision')
    m=Integer(3)**precision
    lam=pow(reciprocal(precision),-1,m)
    if precision<=J:return int(lam)
    return int((lam+Integer(3)**J*lam*lam*((m+1)//2))%m)


def anchor(c,t,n,precision):
    q=Integer(3)**precision
    require(n<=J+1,'anchor uses too many inverse odd departures')
    return int((Integer(c)+pow(Integer(2),t+1,q)*pow(Integer(3),J+1-n,q)*U_mod(precision))%q)


def prefix_floor(t,n,extra_steps=0,extra_odds=0):
    """Necessary odd count from the real size of the translated term.

    This particular bound is for the anchor itself. A later extension by m
    inverse odd steps retains its full shifted leading term (see extension()).
    """
    t+=extra_steps;n+=extra_odds
    # A mixed signed remainder in an extra inverse word can be negative.
    # The callers check that the translation of c alone is positive as well.
    # 3b+1<4D and X>2^(t+1)*3^(1-n)*D imply 3^(p+n-1)>2^(t+p-1).
    low=-1;high=1
    def enough(p):return Integer(3)**(p+n-1)>Integer(1)<<(t+p-1)
    while not enough(high):high*=2
    while high-low>1:
        mid=(low+high)//2
        if enough(mid):high=mid
        else:low=mid
    return high


def extensions(W,cap,cut):
    """All reversed odd blocks of total shortcut length <=cap.

    Return (clock, odds, subtracted numerator, inverse block word, mod3).
    Leading forward halvings are already available in the E^d prefix.
    """
    roots=[]
    def visit(z,r,m,bias,word):
        roots.append((r,m,bias,word,z%3))
        if z%3==0:return
        for j in range(1 if z%3==2 else 2,cap-r+1,2):
            y,rem=divmod((z<<j)-1,3)
            require(rem==0,'inverse block is inexact')
            visit(y,r+j,m+1,(bias<<j)+3**m,word+(j,))
    visit(W%3**(cut+1),0,0,0,())
    return roots


def extended_residue(c,t,n,row,P):
    r,m,bias,_,_=row
    Q=Integer(3)**(P+m)
    W=anchor(c,t,n,P+m)
    x,rem=divmod((((Integer(W)<<r)-bias)%Q),Integer(3)**m)
    require(rem==0,'invalid translated preimage')
    return int(x)


def small_window(Wmod,k,limit):
    """All d through limit, and every second odd run, at precision 3^(k+1)."""
    if Wmod%3==0:return []
    Q=3**k;phase=int(Wmod%3==1)
    G=ternary_log4(1,-(Wmod<<phase),k)
    hits=[]
    for ell,F in simple_values(k):
        d=2*((G-F)%Q)+phase
        if d<=limit:hits.append((ell,d))
    return hits


@lru_cache(maxsize=5)
def simple_values(k):
    return [(l,lifted_F(-1,l,k)) for l in range(1,k+1)]+[(k+1,0)]


class ChunkLog:
    """Exact base-4 discrete logarithms modulo 3^(k+1), in blocks of trits."""
    def __init__(self,k,width=7):
        self.Q=3**k;self.mod=3*self.Q
        self.levels=[];self.initial={};power=4
        for l in range(0,k,width):
            b=min(width,k-l);block=3**b;period=3**l
            factors=[1]
            for _ in range(1,block):factors.append(factors[-1]*power%self.mod)
            if l==0:
                self.initial={pow(v% (3*block),-1,3*block):j for j,v in enumerate(factors)}
                inv=0
            else:inv=-pow(((power-1)//(3*period))%block,-1,block)%block
            self.levels.append((period,block,factors,inv))
            power=factors[-1]*power%self.mod

    def negative_log(self,value):
        x=value%self.mod;d=0
        for period,block,f,inv in self.levels:
            j=self.initial[x%(3*block)] if period==1 else (((x-1)//(3*period))*inv)%block
            d+=period*j
            x=x*f[j]%self.mod
        require(x==1,'discrete log failed its final residue')
        return d


@lru_cache(maxsize=2)
def chunk_window(k):
    log=ChunkLog(k);u=[];q=log.mod
    for l in range(1,k+1):
        den=(1<<(l+1))%q
        x=(den-pow(3,l,q))*pow(den,-1,q)%q
        u.append((log.negative_log(x),l))
    u.append((0,k+1));u.sort()
    return log,u,[v for v,_ in u]


def large_window(W,k,cap):
    """Second, sorted implementation for exhaustive bounded d across many suffixes."""
    if W%3==0:return []
    log,table,keys=chunk_window(k);phase=int(W%3==1)
    D=log.negative_log(-(W<<phase))
    end=(cap-phase)//2
    pairs=circular_keys(keys,table,D,-end,0,log.Q)
    return [(ell,2*((D-F)%log.Q)+phase) for F,ell in pairs]


def prefix_control():
    W=7+(1<<8)*9709;q=349525;found=[]
    for r,m,bias,word,unit in extensions(W,5,20):
        numerator=(W<<r)-bias
        z,rem=divmod(numerator,3**m)
        if rem or z<=0 or not unit:continue
        for d in range(11):
            raw=(z<<d)+1;ell=0
            while raw%3==0:raw//=3;ell+=1
            if ell==0:continue
            v=(raw<<(ell+1))-1;s=0
            while v%3==0:v//=3;s+=1
            if s==0 or (v<<s)%9!=4:continue
            b=((v<<s)-1)//3
            if 0<b<q and b%6==1:
                found.append((b,s,ell,d,word))
    require((153253,4,3,2,(1,1,1,2)) in found,'reverse solver missed the positive control')
    require({r[0] for r in found}=={153253},'unexpected calibration cofactor')
    require(profile(153253,41)[0]==2188 and 128*2188<q,'the positive control needs a rooted lower arm')
    require(profile(3*153253,22)[0]==1572863,'positive upper-arm replay')
    return found


def connected_oversize(c,t,s=250500,logfun=direct_log):
    """Construct the least halving count giving a prescribed initial odd count
    and a cofactor in the correct residue. Independently check size afterwards.
    """
    P=s+1;Q=Integer(3)**P;W=anchor(c,t,J+1,P+1)
    require(W%3!=0 and s>=3,'unit target and positive run required')
    phase=int(W%3==1)
    G=logfun(-(W<<phase),P)
    unit=4*pow(2,-s,9)%9
    correction=Integer(3)**(s-1)*unit*reciprocal(P)
    D=int((G-correction)%Q);d=2*D+phase
    # 1-3^s*unit has no quadratic log term at this precision.
    require((D-G+correction)%Q==0,'wrong lift')
    require(d>=s+2 and (1<<(t-1))>3**J,'height rejection is not established')
    return {'s':s,'d_bits':d.bit_length(),'d_hex_sha256':sha256(format(d,'x').encode()).hexdigest(),
            'unit_mod9':unit,'cofactor_mod6':1,'smaller_than_q':False},d


def minus_table(P,begin,B,cache):
    big=cache/f'H{H}-P{P}-B{B}-A{begin}-table.bin'
    little=cache/f'H{H}-P{P}-B{B}-A{begin}-small.bin'
    cache.mkdir(parents=True,exist_ok=True)
    if not big.exists():
        data,_=stream(P,begin,B,True);write_table(big,data,B)
    if not little.exists():save_small(little,small_values(P,begin),P)
    table=read_table(big,P,B)[2];sm=read_small(little,P,begin)[2];Q=3**P
    for i in range(1,begin):table[i]=(sm[i]<<B)//Q
    table.append(0)
    ordered=sorted((table[i],i) for i in range(1,P+2))
    return ordered,[v for v,_ in ordered],sha256(big.read_bytes()).hexdigest(),sha256(little.read_bytes()).hexdigest()


def run(stems,cap,wide,cache,logfun=direct_log):
    P=H+36;B=128;S=1<<B;Q=3**P;begin=32
    ordered,keys,bt,st=minus_table(P,begin,B,cache)
    require(bt=='8d0b94ed7f0992e94eccb8e614fb0ef9822d1116c680a196c81cdae8d96224c1' and
            st=='756d18d65d0bba5943add9ac98eb14db1d86326142288575958c88e42fb67239','uncertified logarithm table')
    maxerr=2*((P+safety(P))//begin)+1;capunits=(4*S+3**36-1)//3**36
    answer=[]
    for stem in stems:
        info=json.loads(stem.with_suffix('.json').read_bytes());t=info['t'];n=info['count']
        require(n==J+1,'wrong suffix odd count')
        c=int(stem.with_suffix('.hex').read_bytes(),16)
        require(sha256(format(c,'x').encode()).hexdigest()==info['c_hex_sha256'],'incorrect root file')
        # First all-word size bound at this exact suffix. An arbitrary reverse
        # extension of <=wide steps cannot erase more than a factor 3^wide.
        least=prefix_floor(t,n)
        require(c>3**(wide+1) and 2**(t-1)>3**(n+wide),'short extension size bound')
        require(3**(n+wide+65)<2**(t-1),'at least 65 prefix odds are needed throughout')
        base=anchor(c,t,n,wide+65)
        broad=extensions(base,wide,wide+64)
        small_hits=[];units=0
        for row in broad:
            if not row[4]:continue
            units+=1
            # The residue at precision 65 can be read from the *same* anchor.
            r,m,bias,word,_=row
            mod=3**(65+m)
            W=(((base<<r)-bias)%mod)//3**m
            for ell,d in small_window(W,64,(1<<64)+wide):
                small_hits.append((word,ell,d))
        narrow=[row for row in broad if row[0]<=cap and row[4]]
        large=[];checks=[]
        for row in narrow:
            r,m,bias,word,_=row
            # For arbitrary d>P+2, the prefix size gives s+l>d-2, so the
            # necessary log congruence holds at Q. For d<=P+2 use the above
            # bounded survey; if a small candidate survives it is reported.
            W=extended_residue(c,t,n,row,P+1);phase=int(W%3==1)
            G=logfun(-(W<<phase),P)
            f=(G<<B)//Q
            near=circular_keys(keys,ordered,f,-capunits-maxerr,1,S)
            found=[]
            for _,ell in near:
                F=0 if ell==P+1 else exact_F(-1,ell,P)
                D=(G-F)%Q;d=2*D+phase
                if d>P+2 and D<4*3**H:
                    found.append((ell,d.bit_length(),sha256(format(d,'x').encode()).hexdigest()))
            if found:large.append((word,found))
            checks.append((list(word),phase,sha256(format(G,'x').encode()).hexdigest(),len(near)))
        answer.append({'stem':stem.name,'t':t,'c_bits':c.bit_length(),'actual_mod3':base%3,
            'prefix_odds_floor':least,'wide_shortcuts':wide,'wide_words':len(broad),'wide_units':units,
            'bounded_d_through':1<<64,'small_candidates':small_hits,'unrestricted_shortcuts':cap,
            'unrestricted_words':sum(row[0]<=cap for row in broad),'unrestricted_unit_words':len(narrow),
            'large_candidates':large,'logarithm_checks':checks})
        print('stem',stem.name,'unrestricted units',len(narrow),'bounded units',units,
              'possible',len(small_hits),len(large),flush=True)
    return answer


def main():
    p=ArgumentParser(description=__doc__.splitlines()[0]);p.add_argument('stems',nargs='+',type=Path)
    p.add_argument('--cap',type=int,default=5);p.add_argument('--wide',type=int,default=24)
    p.add_argument('--cache',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();require(0<=args.cap<=args.wide<=40,'extension range')
    ans=run(args.stems,args.cap,args.wide,args.cache)
    args.out.write_bytes((json.dumps(ans,indent=2)+'\n').encode())


if __name__=='__main__':main()

"""All-word lattice exclusion for repeated mixed prefixes at a translated state.

A prefix may consist of an arbitrary head, a nonempty word repeated any
positive number of times, and an arbitrary tail. The table limits the odds
in the head and the combined shortcut length of one period and the tail.
There is no bound on the number of repeats or the head's even departures.
"""
from argparse import ArgumentParser
from pathlib import Path
from math import gcd
import json
from check_mixed_visitors import require,hexhash,Integer
from check_mixed_prefixes import anchor,prefix_floor,J


def relation(W,m):
    M=Integer(3)**m
    a,b=M,Integer(W)%M
    u,v=Integer(0),Integer(1)
    target=M.bit_length()//2
    while b.bit_length()>target:
        shift=a.bit_length()-128
        if b.bit_length()<target+138 or shift<=0:
            q=a//b;a,b,u,v=b,a-q*b,v,u-q*v
            continue
        x,y=int(a>>shift),int(b>>shift)
        s,t,p,r=1,0,0,1
        while y.bit_length()>72:
            q,remain=divmod(x,y)
            x,y=y,remain;s,t,p,r=p,r,s-q*p,t-q*r
        na,nb=s*a+t*b,p*a+r*b
        if 0<nb<na<b:
            a,b,u,v=na,nb,s*u+t*v,p*u+r*v
        else:
            q=a//b;a,b,u,v=b,a-q*b,v,u-q*v
    return int(v),-int(b)


def row(c,t,m,required):
    W=anchor(c,t,J+1,m);M=3**m;u,v=relation(W,m)
    require((u*W+v)%M==0 and (u or v),'invalid lattice relation')
    g=gcd(u,v)
    def excludes(length):
        power=Integer(3)**length
        return ((2*abs(Integer(u))+abs(Integer(v)))*power<M and
                (abs(u)//g>power or abs(v)//g>2*power))
    lo,hi=-1,m+1
    while lo+1<hi:
        mid=(lo+hi)//2
        if excludes(mid):lo=mid
        else:hi=mid
    require(lo>=0,'relation did not give an exclusion')
    return {'trits':m,'head_odd_cap':required-m,'period_plus_tail_clock_cap':lo,
            'u_bits':abs(u).bit_length(),'v_bits':abs(v).bit_length(),'gcd':g,
            'u_sha256':hexhash(u),'v_sha256':hexhash(v)}


def main():
    p=ArgumentParser(description=__doc__.splitlines()[0]);p.add_argument('stems',type=Path,nargs='+')
    p.add_argument('--out',type=Path,required=True);args=p.parse_args();ans=[]
    for stem in args.stems:
        s=json.loads(stem.with_suffix('.json').read_bytes());t=s['t'];c=int(stem.with_suffix('.hex').read_bytes(),16)
        require(hexhash(c)==s['c_hex_sha256'],'candidate hash')
        f=prefix_floor(t,J+1)
        rs=[row(c,t,m,f) for m in (f//2,3*f//4,f)]
        ans.append({'stem':stem.name,'prefix_odds_floor':f,'rows':rs})
        print(stem.name,[(r['head_odd_cap'],r['period_plus_tail_clock_cap']) for r in rs],flush=True)
    args.out.write_bytes((json.dumps(ans,indent=2)+'\n').encode())


if __name__=='__main__':main()

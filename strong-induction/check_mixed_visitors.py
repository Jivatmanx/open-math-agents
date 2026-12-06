"""Exact first-hit statistics, mixed inverse suffixes, and the H=2 license.

The trajectory count is the number of odd *departures* before the first
hit of 1 for the shortcut map. A positive odd inverse is (2^j*z-1)/3.
An inverse word is stored in order starting at 5, one byte j per odd step.
"""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
from pathlib import Path
import json

try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def profile(x,t):
    count=0
    for _ in range(t):
        count+=int(x%2)
        x=step(x)
    return x,count


def census(limit):
    """Store only odd starts and combine each odd step with all its halvings.

    An even multiple of an odd start has the same odd total and a larger
    value of first-hit clock minus twice that total.
    """
    require(limit>=1,'positive limit required')
    n=(limit+1)//2
    odds=array('H',[0])*n
    clocks=array('H',[0])*n
    maxodd=maxclock=0;least=0;holder=delta_holder=clock_holder=1
    landmarks={}
    cuts={((4*3**k)-1)//(1<<k):k for k in range(2,100) if ((4*3**k)-1)//(1<<k)<=limit}
    for start in range(3,limit+1,2):
        x=start;p=t=0
        while x>=start:
            high=3*x+1
            v=(high&-high).bit_length()-1
            x=high>>v;p+=1;t+=v
            require(p<10000,'odd first-return computation exceeded its bound')
        p+=odds[x//2];t+=clocks[x//2]
        odds[start//2]=p;clocks[start//2]=t
        if p>maxodd:maxodd,holder=p,start
        if t-2*p<least:least,delta_holder=t-2*p,start
        if t>maxclock:maxclock,clock_holder=t,start
        for bound in (start,start+1):
            if bound in cuts:
                landmarks[str(cuts[bound])]=[maxodd,holder,least,delta_holder]
    return {'limit':limit,'max_first_odds':maxodd,'first_odd_record':holder,
            'min_clock_minus_twice_odds':least,'first_minimizer':delta_holder,
            'max_clock_odd_starts':maxclock,'first_clock_record_odd':clock_holder,
            'landmarks':landmarks}


def inverse_tables(look,max_j,prefer_late):
    require(look>=1 and 4<=max_j<=32,'invalid lookahead or inverse range')
    modulus=3;old=array('H',[0])*3
    first=None
    for depth in range(1,look+1):
        next_mod=3*modulus
        costs=array('H',[65535])*next_mod
        first=bytearray(next_mod)
        for z in range(1,next_mod):
            if z%3==0:continue
            for j in range(1 if z%3==2 else 2,max_j+1,2):
                y=((z<<j)-1)//3%modulus
                if y%3==0:continue
                cost=j+old[y]
                if cost<costs[z] or (prefer_late and cost==costs[z]):
                    costs[z]=cost;first[z]=j
            require(first[z]!=0,'missing coprime odd predecessor')
        old=costs;modulus=next_mod
    return first,modulus


def backwards(n,look=1,max_j=4,prefer_late=False):
    choices,modulus=inverse_tables(look,max_j,prefer_late)
    z=Integer(5);t=0;word=bytearray()
    while len(word)<n:
        chunk=min(32,n-len(word))
        divisor=3**chunk
        r=int(z%(modulus*divisor))
        bias=bits=0;p=1
        for _ in range(chunk):
            j=choices[r%modulus];word.append(j)
            require(j>0,'nonunit inverse step')
            r=((r<<j)-1)//3
            bias=(bias<<j)+p;p*=3;bits+=j
        z,rem=divmod((z<<bits)-bias,divisor)
        require(rem==0 and z>0 and z%2==1 and z%3!=0,'invalid inverse block')
        t+=bits
    return int(z),t,bytes(word)


def audit_word(z,word):
    """Forward replay in an independent block partition, checking every odd input."""
    x=Integer(z);t=0;reversed_word=word[::-1];offset=0
    while offset<len(word):
        js=reversed_word[offset:offset+24]
        bits=sum(js);mask=(1<<bits)-1
        r=int(x&mask);y=r
        for j in js:
            require(y%2==1,'wrong odd input')
            v=3*y+1
            require(v%(1<<j)==0,'wrong halving segment')
            y=v>>j
        x=(x>>bits)*3**len(js)+y
        offset+=len(js);t+=bits
    require(x==5,'forward word misses 5')
    return t,len(word)


def hexhash(x):
    return sha256(format(x,'x').encode('ascii')).hexdigest()


def calibration():
    H=2;J=3;h=20;q=((1<<h)-1)//3;b=153253;U=((1<<(h-2))-1)//3**J
    require(U==9709 and b<q and b%6==1,'source')
    require(profile(b,41)[0]==2188 and 128*2188<q,'lower arm')
    require(profile(3*b,15)==(7+(1<<8)*U,11),'prefix')
    require(profile(7,7)==(5,4) and profile(3*b,22)==(1572863,15),'suffix')
    require(step(3*q)==1572863,'upper rise')
    return {'H':H,'b':b,'U':U,'q':q,'prefix_clock':15,'prefix_odds':11,
            'suffix_clock':7,'suffix_odds':4,'target':1572863}


def benchmark_bounds(record,H=610809):
    J=H+1;N=record['limit'];p=record['max_first_odds'];delta=record['min_clock_minus_twice_odds']
    require(p<J,'table too short for the cycle argument')
    A=3**J
    even_cap=((N+1)*A).bit_length()-1-J-2
    k=-1
    while 4*3**(k+1)<=(N+1)*(1<<(k+1)):k+=1
    require(k>=0,'increase the first-hit census limit')
    require((1<<(2*J+delta+1+k))>=4*3**k*A,'cycle time does not exclude k')
    require(2**(J+even_cap+2)<=(N+1)*A and J+delta>even_cap,'cycle time does not exclude E')
    return {'excludes_k_through':k,'min_P_minus_a':J+k+1,'even_lower_bound':even_cap+1,
            'cycle_clock_floor':2*J+delta}


def main():
    p=ArgumentParser(description=__doc__.splitlines()[0]);p.add_argument('--limit',type=int)
    p.add_argument('--count',type=int);p.add_argument('--look',type=int,default=1)
    p.add_argument('--max-j',type=int,default=4);p.add_argument('--late',action='store_true')
    p.add_argument('--stem',type=Path)
    args=p.parse_args()
    if args.limit:
        record=census(args.limit);print(json.dumps({'first_hits':record,'bounds':benchmark_bounds(record)}))
    elif args.count:
        z,t,word=backwards(args.count,args.look,args.max_j,args.late)
        require(audit_word(z,word)==(t,args.count),'path statistics')
        out={'count':args.count,'t':t,'c_bits':z.bit_length(),'c_hex_sha256':hexhash(z),
             'word_sha256':sha256(word).hexdigest(),'look':args.look,'max_j':args.max_j,'late':args.late}
        if args.stem:
            args.stem.with_suffix('.word').write_bytes(word)
            args.stem.with_suffix('.hex').write_bytes(format(z,'x').encode('ascii'))
            args.stem.with_suffix('.json').write_bytes((json.dumps(out,indent=2)+'\n').encode())
        print(json.dumps(out))
    else: print(json.dumps(calibration()))


if __name__=='__main__':main()

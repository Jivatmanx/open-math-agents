"""Exact equal-clock comparisons for normalized Mersenne starts.

Python integers suffice. Set COLLATZ_GMP to an installed GMP library to
accelerate large products and modular exponentiation on research runs.
"""
from argparse import ArgumentParser
from functools import lru_cache
import ctypes
from ctypes.util import find_library
import os
from time import monotonic

from check_crossing_boxes import block_table, pow9_binary


class MPZ(ctypes.Structure):
    _fields_=[("alloc",ctypes.c_int),("size",ctypes.c_int),("limbs",ctypes.c_void_p)]


class Arithmetic:
    def __init__(self,path):
        self.lib=ctypes.CDLL(path) if path else None
        if not self.lib:
            return
        ptr=ctypes.POINTER(MPZ)
        size=ctypes.c_size_t
        long=ctypes.c_ulong
        self.fun={}
        for name,restype,args in (
            ("init",None,[ptr]),("clear",None,[ptr]),
            ("import",None,[ptr,size,ctypes.c_int,size,ctypes.c_int,size,ctypes.c_void_p]),
            ("export",ctypes.c_void_p,[ctypes.c_void_p,ctypes.POINTER(size),ctypes.c_int,size,ctypes.c_int,size,ptr]),
            ("sizeinbase",size,[ptr,ctypes.c_int]),("mul",None,[ptr,ptr,ptr]),
            ("powm",None,[ptr,ptr,ptr,ptr]),("ui_pow_ui",None,[ptr,long,long])):
            f=getattr(self.lib,"__gmpz_"+name)
            f.argtypes=args
            f.restype=restype
            self.fun[name]=f

    def calc(self,name,values,extra=()):
        data=[]
        try:
            for x in (0,*values):
                obj=MPZ()
                self.fun["init"](obj)
                data.append(obj)
                if x:
                    sb=x.to_bytes((x.bit_length()+7)//8,"little")
                    self.fun["import"](obj,len(sb),-1,1,0,0,sb)
            self.fun[name](*data,*extra)
            sz=(self.fun["sizeinbase"](data[0],2)+7)//8
            buf=ctypes.create_string_buffer(sz)
            self.fun["export"](buf,None,-1,1,0,0,data[0])
            return int.from_bytes(buf.raw,"little")
        finally:
            for obj in data:self.fun["clear"](obj)

    def mul(self,x,y):
        if not self.lib or min(x.bit_length(),y.bit_length())<32000:
            return x*y
        return self.calc("mul",(x,y))

    @lru_cache(maxsize=4096)
    def three(self,p):
        if not self.lib or p<15000:return 3**p
        return self.calc("ui_pow_ui",(),(3,p))

    def normalized(self,k,t):
        if self.lib and t>4096:
            return (self.calc("powm",(9,k,1<<(t+3)))-1)//8
        return (pow9_binary(k,t+3)-1)//8


arith=Arithmetic(os.environ.get("COLLATZ_GMP") or find_library("gmp"))


@lru_cache(maxsize=100)
def mask(t):
    return (1<<t)-1


def advance(x,t):
    """Return the integer landing and odd count without constructing X_K."""
    if t<=384:
        rows=block_table()
        p=0
        for _ in range(t//12):
            s,b,o=rows[x&4095]
            x=s*(x>>12)+b
            p+=o
        for _ in range(t%12):
            bit=x&1
            p+=bit
            x=(3*x+1)//2 if bit else x//2
        return x,p
    a=12*(t//24)
    b=t-a
    low,p=advance(x&mask(a),a)
    mid=low+arith.mul(x>>a,arith.three(p))
    tail,j=advance(mid&mask(b),b)
    return tail+arith.mul(mid>>b,arith.three(j)),p+j


def census(h,t,width=None):
    """Test every admissible gap, or the requested initial portion, at t.
    A balanced contact earlier than t persists until this endpoint.
    """
    K=3**h+1
    R=arith.normalized(K,t)
    target,p=advance(R,t)
    bound=min(K-1,(t-p)//2)
    width=bound if width is None else min(width,bound)
    if not width:return p,bound,0,None
    # At a common low representative for a short bank of exponents,
    # matching grades cancel the omitted high bits identically.
    chunk=128
    for lo in range(1,width+1,chunk):
        hi=min(width,lo+chunk-1)
        low=arith.normalized(K-hi,t)
        for d in range(hi,lo-1,-1):
            end,j=advance(low,t)
            if j==p+2*d:
                rep=low&mask(t)
                slope=arith.three(2*d)
                carry=(arith.mul(slope,rep)+(slope-1)//8-R)>>t
                bare=end-arith.mul(low>>t,arith.three(j))
                if bare==target+arith.mul(carry,arith.three(p)):
                    return p,bound,width,d
            low=9*low+1
    return p,bound,width,None


def sieve(h,t,width=None,verbose=False):
    """Coalesce earlier arms on exact low representatives before long replays.

    Each representative stands for a set of exponents known to have the
    same landing and adjusted count by the current clock. Keeping the largest
    gap improves the even-count exclusion at the requested final clock.
    """
    K=3**h+1
    first_gap=min(K-1,t//2) if width is None else min(width,K-1,t//2)
    common=arith.normalized(K-first_gap,t)
    def low_at(gap,clock):
        # One large modular power for all exponents and all clocks in a run.
        delta=first_gap-gap
        if delta==0:return common&mask(clock)
        if 4*delta<=clock+3:
            f=arith.three(2*delta)
        elif arith.lib and clock>4096:
            f=arith.calc("powm",(9,delta,1<<(clock+3)))
        else:
            f=pow(9,delta,1<<(clock+3))
        return (arith.mul(common&mask(clock),f)+(f-1)//8)&mask(clock)
    target=low_at(0,t)
    target_end,p=advance(target,t)
    even=t-p
    bound=min(K-1,even//2)
    width=bound if width is None else min(width,bound)
    arms=list(range(width,-1,-1))
    phases=[]
    s=48
    while s<t:
        phases.append(s)
        s*=4
    phases.append(t)
    for s in phases:
        kept=[]
        i=0
        while i<len(arms):
            start=arms[i]
            span=min(max(32,s//4),start)
            base=low_at(start,s)
            prev_gap=start
            x=base
            seen={}
            while i<len(arms) and arms[i]>=start-span:
                d=arms[i]
                if prev_gap!=d:
                    f=arith.three(2*(prev_gap-d))
                    x=arith.mul(x,f)+(f-1)//8
                    prev_gap=d
                end,o=advance(x,s)
                grade=o+2*(start-d)
                key=(end,grade)
                if key in seen:
                    if d==0:
                        return p,bound,width,seen[key],s
                else:
                    seen[key]=d
                    # A prefix cannot spend more even steps than the final
                    # comparison allows. At the last clock equality is needed.
                    if d==0 or (s-o<=even-2*d and (s<t or s-o==even-2*d)):
                        kept.append(d)
                i+=1
        arms=kept
        if verbose:
            suffix=f" {arms[:-1]}" if len(arms)<=10 else ""
            print(f"clock {s}: {len(arms)-1} source representatives{suffix}",flush=True)
        if arms==[0]:
            return p,bound,width,None,None
    # Different blocks may have had different common representatives.
    # Check every surviving gap against the original target explicitly.
    for d in arms:
        if d==0:continue
        low=low_at(d,t)
        end,o=advance(low,t)
        f=arith.three(2*d)
        carry=(arith.mul(f,low)+(f-1)//8-target)>>t
        if o==p+2*d and end==target_end+arith.mul(carry,arith.three(p)):
            return p,bound,width,d,t
    return p,bound,width,None,None


def check_small():
    from check_crossing_boxes import prefix
    for h in (2,3,4):
        k=3**h+1
        x=(9**k-1)//8
        for t in (17,250,511,1024,3072):
            assert arith.normalized(k,t)==x&mask(t)
            assert advance(x,t)==prefix(x,t)
            p,bound,width,d=census(h,t)
            ex,j=prefix(x,t)
            actual=[g for g in range(1,min(k-1,(t-j)//2)+1)
                    if prefix((9**(k-g)-1)//8,t)==(ex,j+2*g)]
            assert (d in actual) if actual else d is None
            _,_,_,d,s=sieve(h,t)
            assert (d in actual) if actual else d is None


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--H",type=int,default=90)
    parser.add_argument("--clock",type=int,nargs="+",required=True)
    parser.add_argument("--width",type=int)
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("--sieve",action="store_true")
    parser.add_argument("--verbose",action="store_true")
    arg=parser.parse_args()
    if arg.H<0 or any(t<1 for t in arg.clock) or (arg.width is not None and arg.width<0):
        parser.error("H and width must be nonnegative and all clocks positive")
    if arg.self_test:check_small()
    for t in arg.clock:
        start=monotonic()
        if arg.sieve:
            p,b,w,g,s=sieve(arg.H,t,arg.width,arg.verbose)
        else:
            p,b,w,g=census(arg.H,t,arg.width)
            s=t if g else None
        print(f"H={arg.H} t={t} p={p} possible_gaps=1..{b} search_window=1..{w} meeting={g} clock={s} seconds={monotonic()-start:.2f}",flush=True)

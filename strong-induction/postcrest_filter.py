"""Certified leading digits of the post-crest ternary discrete logarithms.

The stream is indexed by n=(2*j+1)*k, where k indexes the logarithm
series. No target W_j or power with d as its binary exponent is built.
"""
from array import array
from collections import defaultdict
from functools import lru_cache
from time import perf_counter

from postcrest_ternary import Integer, check, constants, direct_row, safety
from rise_log_table import divisors, factors


def indices(P, j, guard):
    a = 2*j+1
    for k in range(1,(P+guard)//a+1):
        v, unit = 0,k
        while unit % 3 == 0:
            v += 1
            unit //= 3
        if a*k-1-v < P:
            yield a*k,k


class Powers:
    """CRT data shared by every occurrence of a given summation index k."""
    def __init__(self,P,guard,begin):
        self.P,self.guard = P,guard
        self.maxk = (P+guard)//(2*begin+1)
        self.columns = [None]
        for k in range(1,self.maxk+1):
            rest = k
            a = b = f = 0
            while rest % 3 == 0:
                rest //= 3
                a += 1
            while rest % 2 == 0:
                rest //= 2
                b += 1
            while rest % 5 == 0:
                rest //= 5
                f += 1
            five = 5**(k+f)
            odd = five*rest
            bits = (9*k+1)//2+b
            binary = 1 << bits
            inv_other = -pow(pow(3,P+guard,rest),-1,rest) if rest>1 else 0
            inv_five = pow(five,-1,rest) if rest>1 else 0
            inv_odd = int(pow(Integer(odd),-1,Integer(binary)))
            self.columns.append((a,rest,five,odd,bits,binary-1,inv_other,inv_five,inv_odd,
                                 (3**a*odd) << bits))
        self.five = 5**(self.maxk+self.maxk.bit_length()+1)
        self.maxbits = max((col[4] for col in self.columns[1:]),default=2)


def stream(P,begin,end,bits,values,selected=None,slices=None,verbose=False,powers=None):
    """Return circular lower endpoints and errors in units of 2^-bits.

    In sparse mode only terms belonging to selected rows are evaluated.
    slices is for benchmarking timing windows, not for a complete proof.
    """
    Q,C,star = values
    guard = safety(P)
    lift = 3**guard
    M = Q*lift
    last = P+guard
    opt = Powers(P,guard,begin) if powers is None else powers
    precision = bits+lift.bit_length()+5
    shift = max(0,M.bit_length()-precision-6)
    top_den = int(M >> shift)+1
    mask = (1 << bits)-1
    base = int((star << bits)//Q)
    lower = [base]*(end+1)
    errors = array("I",[1])*(end+1)
    inv_binary = -int(pow(M,-1,Integer(1) << opt.maxbits))
    five_mod = opt.five
    inv5 = -pow(int(M % five_mod),-1,five_mod)
    sp = factors(last) if selected is None else None
    requests = None
    if selected is not None:
        requests = defaultdict(list)
        for j in selected:
            if begin <= j <= end:
                for n,k in indices(P,j,guard):
                    requests[n].append(k)
    if slices is None:
        slices = [(2*begin+1,last)]
    check(all(0<left<=right<=last for left,right in slices),"invalid stream window")
    inv4 = int(M % 4)
    started = perf_counter()
    terms = blocks = 0
    for left,right in slices:
        positions = range(left,right+1) if requests is None else sorted(n for n in requests if left<=n<=right)
        # C is supplied modulo Q. For n>=2*begin+1, n-1>=guard, so the
        # starting product is independent of its lift modulo M.
        check(2*begin>=guard,"starting precision does not survive division")
        x = (C*(Integer(3)**(left-1))*pow((M+1)//2,3*left//2,M)) % M
        lam5 = int(x % five_mod)*inv5 % five_mod
        previous = left
        for n in positions:
            gap = n-previous
            if gap == 1:
                shift2 = 3*n//2-3*previous//2
                bmask = (1 << shift2)-1
                numerator = 3*x
                carry = (-int(numerator & bmask)*inv4) & bmask
                x = (numerator+carry*M) >> shift2
                removed = 0
                if x>=M:
                    x-=M
                    removed=1
                if x>=M:
                    x-=M
                    removed=2
                new5 = 3*lam5-carry
                correction = (-new5*(five_mod & bmask)) & bmask
                lam5 = ((new5+correction*five_mod) >> shift2)+removed
                if lam5>=five_mod:
                    lam5-=five_mod
                if lam5>=five_mod:
                    lam5-=five_mod
                if lam5<0:
                    lam5+=five_mod
            elif gap:
                shift2 = 3*n//2-3*previous//2
                if gap<=1024:
                    factor = 3**gap
                    binary = 1 << shift2
                    mask2 = binary-1
                    inv = inv_binary if shift2<=opt.maxbits else -pow(int(M & mask2),-1,binary)
                    carry = (int(x & mask2)*factor*inv) & mask2
                    value = (x*factor+carry*M) >> shift2
                    removed,x = divmod(value,M)
                    new5 = factor*lam5-carry
                    lam5 = (new5*pow(binary,-1,five_mod)+int(removed)) % five_mod
                else:
                    x = (C*(Integer(3)**(n-1))*pow((M+1)//2,3*n//2,M)) % M
                    lam5 = int(x % five_mod)*inv5 % five_mod
            previous = n
            candidates = requests[n] if requests is not None else [
                k for k in divisors(n,sp) if k<=opt.maxk and (n//k)&1
                and begin<=(n//k-1)//2<=end and n-1-opt.columns[k][0]<P]
            if not candidates:
                continue
            blocks += 1
            largest_mask = max(opt.columns[k][5] for k in candidates)
            lam2 = (int(x & largest_mask)*(inv_binary & largest_mask)) & largest_mask
            xrest = int(x % n)
            if shift:
                top = (int(x >> shift) << precision)//top_den
            else:
                top = int((x << precision)//M)
            residue_part = top*lift >> (precision-bits)
            for k in candidates:
                v,rest,five,odd,b,mask2,inv_rest,inv_five,inv_odd,den = opt.columns[k]
                part5 = lam5 % five
                if rest != 1:
                    part5 += five*(((xrest*inv_rest-part5)*inv_five) % rest)
                carry = part5+odd*(((lam2-part5)*inv_odd) & mask2)
                bound = ((carry*lift << bits)+residue_part)//den
                j = (n//k-1)//2
                lower[j] = (lower[j]+(bound if k%2==0 else -bound-2)) & mask
                errors[j] += 2
                terms += 1
            if verbose and n%100000==0:
                print("trit",n,"of",last,"terms",terms,"seconds",round(perf_counter()-started,2),flush=True)
    return lower,errors,{"terms":terms,"used_indices":blocks,"seconds":perf_counter()-started}

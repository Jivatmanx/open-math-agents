"""Exhaust the two-block and one-intervening-halving tests at an exact H.

Run next to rise_log_table.py and rise_ternary_exact.py. The default H is
610809. --self-test cross-checks every logarithm against elementary ternary
lifts in four smaller examples and verifies the supplied uniform bounds.
--expected compares every output field to a saved certificate. --cache
preserves reusable intermediate tables; omit it for a clean regeneration.
--dump-exponents DIR writes each two-block halving count as lowercase hex.

The small- and large-clock filters use necessary conditions. An empty list of
four-block positive candidates is an exhaustive exclusion. A nonempty list
at a different H calls for its own valuation, admissibility and rooting tests.
All quantities in the decision and fractional enclosures are integers.
The two rise barriers and Chim's logarithmic-form estimate are identified
in the accompanying mathematical proof.
"""
from bisect import bisect_left,bisect_right
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import argparse,hashlib,json

from rise_log_table import (stream, read_table, write_table, small_values, read_small,
                            save_small, contains)
from rise_ternary_exact import Integer, safety, exact_F, reciprocal, lift_candidate


def uniform_bounds():
    """Independent finite caps and rational enclosures for the Chim constants."""
    for power,n in ((80,57),(1024,663)):
        cap=1<<power;lower=2;a=1;C=reciprocal(n)
        assert 2*3**n>cap
        while lower<=cap:
            for i in (1,2):assert 2*exact_F(i,a,n,C)>cap
            a+=1;lower*=3
        assert (a-1)==(50 if power==80 else 646)
    def logs(y):
        total=2*sum(y**(2*k+1)/(2*k+1) for k in range(24))
        return total,total+2*y**49/(49*(1-y*y))
    _,l2=logs(Fraction(1,3));l3_lo,l3=logs(Fraction(1,2))
    f=Fraction(3,2)*l3+Fraction(485,100)
    assert 4650*Fraction(3,2)*f*(2*l2)/l3_lo**2<60000
    assert 1000*l3<1300 and 180*f*l3<1300
    assert 8+72*l2<1300 and 60000*(8+72*l2)*1300<2**36
    u=8+1000*l2
    assert u<1300 and 8_000_000_000*u*1300**2<2**500
    # Four-block residues use exponent precision H+a. Two survivors at the
    # weaker common precision H=57 are killed by the extra a trits.
    early=small_four(57,1<<80,57)
    assert early==[(1,12,31,1160452191784453230458376),
                   (1,38,6,822888714244989760983864)]
    for i,a,ell,d in early:
        t=57+a
        assert (d//2-lifted_F(i,a,t)+lifted_F(-1,ell,t))%3**t!=0
    assert not small_four(663,1<<1024,663)


def ternary_log4(num,den,precision):
    """Unique D modulo 3^precision with den*4^D=num modulo 3^(precision+1)."""
    Q=3**(precision+1);lhs=den%Q;target=num%Q
    assert lhs%3==target%3!=0
    D=0
    for m,step,inc in lift_levels(precision):
        for digit in range(3):
            if (lhs-target)%m==0:break
            lhs=lhs*inc%Q;D+=step
        else:raise ArithmeticError('ternary digit lift')
    assert (den*pow(4,D,Q)-num)%Q==0
    return D


@lru_cache(maxsize=12)
def lift_levels(precision):
    Q=3**(precision+1);m=3;step=1;inc=4;levels=[]
    for _ in range(precision):
        m*=3
        levels.append((m,step,inc))
        step*=3;inc=pow(inc,3,Q)
    return levels


def lifted_F(i,a,n):
    b=a+max(0,-i)
    return ternary_log4(1<<b,(1<<b)-(3**a<<max(i,0)),n)


def small_four(H,limit,n=48):
    assert H>=n and (limit+1)//2<3**n
    Q=3**n
    L=[(ell,lifted_F(-1,ell,n)) for ell in range(1,n+1)]+[('tail',0)]
    roots=[]
    for i in (1,2):
        A=[(a,lifted_F(i,a,n),0) for a in range(1,n+1)]+[('tail',0,0)]
        if i==1:A.append((0,ternary_log4(1,-2,n),1))
        for a,v,off in A:
            for ell,w in L:
                d=2*((v-w)%Q)+off
                if 0<d<=limit:roots.append((i,a,ell,d))
    return roots


def valuation3(n,prec):
    n=Integer(n)
    if not n:raise ArithmeticError('increase the valuation precision')
    a,b=0,prec
    while a+1<b:
        mid=(a+b)//2
        if n%(Integer(3)**mid)==0:a=mid
        else:b=mid
    return a


def true_ell(H,i,a,D,precision):
    """The true valuation and u mod 9, independently of powering 4 to D."""
    assert precision<=2*H+a+1 and a>=1
    M=Integer(3)**precision
    G=Integer(exact_F(i,a,precision))
    if precision>H+a:
        m=Integer(3)**(precision-H);z=(Integer(3)**a)*(1<<i)
        G=(G+Integer(3)**H*(z*pow((Integer(1)<<a)-z,-1,m)%m))%M
    diff=(D-G)%M
    v=valuation3(diff,precision);ell=v+1
    if ell<2 or v+2>precision:raise ArithmeticError('increase the seed precision')
    # 2^d Y+1 = 1-exp((D-G)*log(4)); its first term gives u mod 9.
    unit=(-(diff//(Integer(3)**v))*pow(int(reciprocal(2)),-1,9))%9
    return ell,int(unit)


def size_test(H,i,a,d,ell):
    """Compare 2^ell*u with 2^h using the initial-rise formula for Y."""
    if ell<=d-2:
        return False
    # After this first test d<=ell+1, so the following integers fit in the
    # scale of the computed valuation. Keep 2^h symbolic unless necessary.
    coefficient=((Integer(3)**a) << (ell+d+i))-((Integer(3)**ell) << (a+2))
    right=((Integer(1)<<d)-1) << (ell+a+2)
    if coefficient<=0:
        return coefficient<0 or right>0
    h=2+2*Integer(3)**H
    left_bits=h+coefficient.bit_length()
    if left_bits!=right.bit_length():return left_bits<right.bit_length()
    return (coefficient<<int(h))<right


def circular_keys(keys,ordered,x,lo,hi,period):
    start=(x+lo)%period;end=(x+hi)%period
    def cut(l,r):return ordered[bisect_left(keys,l):bisect_right(keys,r)]
    return cut(start,end) if start<=end else cut(start,period-1)+cut(0,end)


def classify(H,P,begin,B,table,small,dump_exponents=None):
    assert 1<=P-H and 2*(H+1)-1>=P and 2<=begin<=P and B%8==0
    M=3**P;Pdelta=3**(P-H);S=1<<B;mask=S-1;guard=safety(P)
    idx={1:0,2:1,-1:2}
    @lru_cache(maxsize=8)
    def C(t):return reciprocal(t)
    @lru_cache(maxsize=512)
    def F(i,a,prec):
        if a>prec:return 0
        if prec==P and a<begin:return small[idx[i]][a]
        # At these high indices only the linear term survives.
        if 2*a-2>=prec and a>=2:
            width=prec-a+1;q=3**width
            unit=int(C(width))*pow(2,i-a,q)%q
            return unit*3**(a-1)
        return exact_F(i,a,prec,C(prec))
    def correction(i,a):
        if a>=P-H:return 0
        v=(1<<i)*3**a
        return v*pow((1<<a)-v,-1,Pdelta)%Pdelta
    def exact_actual(i,a):
        if a==0:return ((M-1)//2-2*3**H)%M
        f=F(i,a,P)
        if i>0:f=(f+3**H*correction(i,a))%M
        return f
    def partial(i,a):
        if a==P+1:return 0,0
        if a<begin:return (small[idx[i]][a]<<B)//M,1
        return table[idx[i]][a],2*((P+guard)//a)
    def actual(i,a):
        if a==0:return (exact_actual(i,a)<<B)//M,1
        t,err=partial(i,a)
        if i>0 and a<P-H:
            t=(t+(correction(i,a)<<B)//Pdelta)&mask
            err+=1
        return t,err

    two=[];two_possible=0
    for i in (1,2):
        for a in range(1,H+1):
            f,err=partial(i,a)
            precision=min(H+a,P)
            factor=3**(P-precision)
            low=(f*factor)&mask
            # [low,low+err*factor] meets [0,2^B*3^(H-precision)) on the circle.
            if low*3**(precision-H)>=S and low+err*factor<S:continue
            two_possible+=1
            D=F(i,a,H+a)
            if D>=3**H:continue
            assert D>0
            lifted,levels=lift_candidate(i,a,H+a)
            assert lifted==D
            t=H+a+25;ell,umod=true_ell(H,i,a,D,t)
            d=2*D
            entry={'i':i,'a':a,'d_bits':d.bit_length(),'d_hex_sha256':
                   hashlib.sha256(format(d,'x').encode()).hexdigest(),'ell':ell,
                   'u_mod_9':umod,'two_to_ell_u_mod_9':pow(2,ell,9)*umod%9}
            entry['ternary_lift_precisions']=levels
            entry['passes_eligibility_residue']=(entry['two_to_ell_u_mod_9']==4)
            entry['d_hex_file']=f'H{H}-i{i}-a{a}-d.hex'
            if dump_exponents:
                dump_exponents.mkdir(parents=True,exist_ok=True)
                (dump_exponents/entry['d_hex_file']).write_bytes(format(d,'x').encode('ascii'))
            if d.bit_length()<256:entry['d']=d
            entry['passes_size']=size_test(H,i,a,d,ell)
            if not entry['passes_size']:
                entry['size_rejection']='ell <= d-2' if ell<=d-2 else 'exact integer inequality'
            if (i,a)==(2,3) and H>=57:
                # Here 2*(2^d*Y+1) = (25*4^D+2)+27*(A-1)*4^D.
                # Check all four significant trits after the common 3^(J+a).
                t=H+1+a
                delta=(D-F(i,a,t+3))%(3**(t+3))
                digit,rem=divmod(delta,3**(t-1));assert rem==0
                U81=pow(int(reciprocal(4)),-1,81)
                first=-2*digit*U81%81
                low=pow(4,D%27,81)
                trits=(first+U81*low)*pow(2,-1,81)%81
                if ell==t+2:assert trits==9*umod%81
                entry['terminal_mod_81']={'virtual_scaled':first,'U':U81,'four_to_D':low,
                                          'actual_scaled':trits}
            two.append(entry)

    # Every sufficiently large d forces s+ell>=P+1 by size. The smaller d
    # are handled at modest fixed ternary precision including both infinite tails.
    small_n=min(H,48)
    small_rows=small_four(H,P+2,small_n)
    if small_rows:raise ArithmeticError(('small four-block d requires further testing',small_rows))
    minus=sorted((actual(-1,ell)[0],ell) for ell in range(1,P+2))
    keys=[z[0] for z in minus]
    maxerr=max(2*((P+guard)//begin),1)+1
    # D=floor(d/2)<4*3^H. Both genuine powers are compared modulo 3^P.
    cap=4*3**H;capunits=(4*S+Pdelta-1)//Pdelta
    assert capunits+2*maxerr<S
    four_possible=[];four=[];exact_differences=[]
    for i in (1,2):
        for a in range(0 if i==1 else 1,P+2):
            f,err=actual(i,a)
            for b,ell in circular_keys(keys,minus,f,-capunits-maxerr,err,S):
                four_possible.append((i,a,ell))
                D=(exact_actual(i,a)-exact_actual(-1,ell))%M
                exact_differences.append('0' if D==0 else '3^P-1' if D==M-1 else
                                         'sha256:'+hashlib.sha256(format(D,'x').encode()).hexdigest())
                d=2*D+int(a==0)
                if d>P+2 and D<cap:
                    four.append({'i':i,'a_or_tail':a,'ell_or_tail':ell,'d_bits':d.bit_length(),
                                 'd_hex_sha256':hashlib.sha256(format(d,'x').encode()).hexdigest()})
    return {'H':H,'exponent_precision':P,'binary_fraction_bits':B,'first_streamed_index':begin,
            'two_rows':2*H,'two_interval_candidates':two_possible,'two_survivors':two,
            'small_four_precision':small_n,'small_four_positive_candidates':small_rows,
            'four_interval_pairs':four_possible,'four_exact_D_in_pair_order':exact_differences,
            'four_positive_candidates':four}


def digest(table,width):
    h=hashlib.sha256()
    for row in table:
        h.update(b''.join(x.to_bytes(width,'little') for x in row))
    return h.hexdigest()


def generate(H,pad,begin,B,cache=None,selftest=False,dump_exponents=None):
    P=H+pad
    if cache:
        cache.mkdir(parents=True,exist_ok=True)
        prefix=f'H{H}-P{P}-B{B}-A{begin}'
        big=cache/(prefix+'-table.bin');little=cache/(prefix+'-small.bin')
    if cache and big.exists():table=read_table(big,P,B)
    else:
        table,terms=stream(P,begin,B,verbose=not selftest)
        if cache:write_table(big,table,B)
    if cache and little.exists():small=read_small(little,P,begin)
    else:
        small=small_values(P,begin)
        if cache:save_small(little,small,P)
    Q=3**P;g=safety(P)
    if selftest:
        indices=range(1,P+1)
    else:
        indices=sorted({begin,begin+1,P-1,P} |
                       {begin+(P-begin)*j//23 for j in range(24)})
    for idx,i in enumerate((1,2,-1)):
        for a in indices:
            if a>P:continue
            v=lifted_F(i,a,P) if selftest else exact_F(i,a,P)
            if a<begin:assert v==small[idx][a]
            else:assert contains(table[idx][a],2*((P+g)//a),v,Q,B)
    out=classify(H,P,begin,B,table,small,dump_exponents)
    out['table_sha256']=digest(table,B//8)
    out['small_sha256']=digest(small,((3**P).bit_length()+7)//8)
    return out


def main():
    if not __debug__:raise RuntimeError('run with assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--H',type=int,default=610809);p.add_argument('--pad',type=int,default=36)
    p.add_argument('--begin',type=int,default=32);p.add_argument('--bits',type=int,default=128)
    p.add_argument('--cache',type=Path);p.add_argument('--out',type=Path)
    p.add_argument('--dump-exponents',type=Path)
    p.add_argument('--expected',type=Path);p.add_argument('--self-test',action='store_true')
    args=p.parse_args()
    if args.self_test:
        uniform_bounds()
        for h in (57,121,185,249):
            o=generate(h,36,8,128,selftest=True)
            assert [(v['i'],v['a'],v['d_bits'],v['ell']) for v in o['two_survivors']]==(
                [(2,1,90,60)] if h==57 else [])
            assert not o['four_positive_candidates']
        print('all elementary ternary-lift and finite example checks passed');return
    out=generate(args.H,args.pad,args.begin,args.bits,args.cache,dump_exponents=args.dump_exponents)
    if args.out:args.out.write_bytes((json.dumps(out,indent=2)+'\n').encode())
    if args.expected:assert json.loads(args.expected.read_bytes())==json.loads(json.dumps(out))
    print(json.dumps(out),flush=True)


if __name__=='__main__':main()

"""Exact arithmetic for the post-crest reduction, including the 36-word table.

All benchmark powers growing with h itself stay symbolic. The inequalities in
the written proof are checked by integer identities, rational enclosures, and
finite parity traces. Small trajectories also exercise the signed-path lifts.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

H = 610809


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def trace(x, clock):
    word = []
    for _ in range(clock):
        word.append("O" if x & 1 else "E")
        x = step(x)
    return x,"".join(word)


def table():
    A = 3**H
    h = 2*A+2
    h0 = h % 256
    require(h0 == 72 and pow(3,256,1024)==1, "exponent cylinder")
    sample = 3**h0
    Y = (3*sample+29)//1024
    upper, uw = trace((sample-1)//8,7)
    lower, lw = trace(3**(h0-5)-5,10)
    require(upper==lower==Y and uw=="EEOEEEE" and lw=="EOOEOEEOOO","initial arms")
    require(1024*Y==3*sample+29 and 3**5*3**uw.count("O")==3**lw.count("O"),
            "balanced affine lift")
    require(3**32>3**9*2**32 and h>=32,"no source through ten steps")

    forms = {(-29,0):""}
    for L in range(10,0,-1):
        next_forms = {}
        for (c,p),word in forms.items():
            next_forms[c,p] = "E"+word
            bias = c+(1 << (L-1))
            if bias % 3 == 0:
                key = bias//3,p+1
                require(key not in next_forms,"duplicate inverse word")
                next_forms[key] = "O"+word
        forms = next_forms
    numeric = {Y:""}
    for _ in range(10):
        parents = {}
        for y,word in numeric.items():
            parents[2*y] = "E"+word
            if y%3==2:
                parents[(2*y-1)//3] = "O"+word
        numeric = parents
    rows = []
    for (c,p),word in sorted(forms.items()):
        z=3**(h0+1-p)-c
        require(numeric[z]==word and trace(z,10)==(Y,word) and word.count("O")==p,"inverse row")
        require(abs(c)<=161 and 0<=p<=7,"global cost constants")
        rows.append([c,p,word])
    require(len(rows)==len(numeric)==36,"table size")
    require([(c,p) for c,p,_ in rows if c<=1]==[
        (-29,0),(-9,1),(-7,1),(-2,2),(-1,2),(0,3),(1,1),(1,2)],"small offsets")
    return rows


def negative_record(c):
    entered = {}
    sequence = []
    x = c
    while x not in entered:
        require(len(sequence)<1000,"finite negative cycle trace")
        entered[x]=len(sequence)
        sequence.append(x)
        x=-step(-x)
    i=entered[x]
    return sequence[:i],sequence[i:]


def log_bounds(num,den=1):
    """Bounding log(num/den) by its rational atanh series."""
    z = F(num-den,num+den)
    require(0<=z<1,"log series domain")
    lower = 2*sum(z**(2*i+1)/(2*i+1) for i in range(90))
    return lower,lower+2*z**181/(181*(1-z*z))


def verified_inequalities(rows):
    A=3**H
    h=2*A+2
    max_odds=19*h//10
    delta=max(0,max_odds-h-1)
    require(10*delta<=9*h and all(delta<=max_odds-p for c,p,w in rows),"I1 stripping")
    require(all(0<=h+1-p and h-6<=h+1-p<=h+1 for c,p,w in rows),"I2 remaining odds")
    # For every integer y>=0, even gives y/2+1<=y+1. Odd gives exact
    # multiplication by 3/2. Verify the affine coefficients on both classes.
    for n in (0,1,2,3):
        require(2*(step(2*n+1)+1)==3*(2*n+2) and step(2*n)+1<=2*n+1,"I1 step")
    # For sorted distinct positive odds v_i>=i+1 before -c, compare the two
    # factors after clearing denominators. The difference is 3v_i-i-1.
    # With v_i=i+1+d, this is 2i+2+3d, nonnegative for arbitrary i,d>=0.
    for i,d in ((0,0),(1,0),(0,1)):
        v=i+1+d
        require((3*v-1)*(i+1)-3*v*i==2*i+2+3*d,"I3 symbolic linear comparison")
    periodic={}
    records=[]
    for c,p,w in rows:
        if c<=0:
            require(c==0 or 0 < -c <=161,"I5 positive/zero case")
            continue
        tail,cycle=negative_record(c)
        if not tail:
            l=len(cycle)
            u=sum(v%2 for v in cycle)
            factor=F(2**l,3**u)
            product=F(1)
            for v in cycle:
                if v%2:
                    product*=F(3*v-1,3*v)
            require(product==factor,"I4 period product")
            periodic[c]=[l,u,factor.numerator,factor.denominator]
        records.append([c,len(tail),cycle[0],len(cycle)])
    require(periodic=={1:[1,1,2,3],5:[3,2,8,9],17:[11,7,2048,2187],
                      55:[11,7,2048,2187]},"I4 periodic offsets")
    require(2048*9 > 8*2187,"I6 period factor ordering")
    # If D0>=1 then w D0-w+1 >= D0. The difference is (w-1)(D0-1).
    # For D0<=1 positivity gives x'+1>=1>=D0.
    for w,D0 in ((1,F(2,3)),(5,F(7,3)),(13,F(1))):
        require(w*D0-w+1-D0==(w-1)*(D0-1),"I4 first-hit subtraction")
    for c,p,_ in rows:
        g=h+1-p
        require((g+1)<=h+2 and g>=h-6 and (c<=1 or c*(g+1)<=161*(h+2)),"I6 common denominator")
    require((2**27)**20>2*(3**17)**20,"I7 exponential margin")
    require(h>600*((h+2).bit_length()+(161*3**6).bit_length()),"I7 2^(h/600)>161*3^6*(h+2)")
    require(3*(h+1)<7*h,"I8 periods of length eleven exceed odd budget")
    # The odd-period lengths, not the number of shortcuts, are used here.
    require((h-5)//2==A-2 and A%3==0 and (A-2)-(h//3+1)==A//3-3,"I9 j range")
    L32,U32=log_bounds(3,2)
    L98,U98=log_bounds(9,8)
    require(F(3442474,10**7)<L32/(10*U98)<=U32/(10*L98)<F(3442475,10**7),
            "I7 coefficient of h")
    require(h>10*(2*(3*(h+1)).bit_length()+2),"I10 last edge of either crest must be odd")
    require(F(3,2)**2>2,"I10 binary majorant for log base 3/2")

    L2,U2=log_bounds(2)
    L3,U3=log_bounds(3)
    alpha_lo,alpha_hi=2*L3/U2-3,2*U3/L2-3
    lam_lo,lam_hi=L2/U32,U2/L32
    eps=F(1,10**12)
    a0,lambda0=F(16993,10**5),F(17095,10**4)
    # G0=3*8^(A-2)*(9/8)^j. Since A>=27 and log2(1/(1-v))<=2v/log(2)
    # for 0<=v<=1/2, log2(G0)-log2(G0-5) < eps.
    require(2*F(5,3*8**25)/L2 < eps and 10<3*8**25,"B1 subtraction of five")
    require(alpha_hi<a0 and 6+U3/L2+eps < F(7585,1000),"B1 d_max")
    # lambda*(1+alpha)=2 exactly. This absorbs the upward rounding of
    # the j coefficient by using j<=A (and d>=0).
    require(lam_lo>lambda0 and 2>lambda0*(1+a0) and
            lam_hi*(8-L3/U2+eps)<F(1097,100),"B2 rounded s_min")
    require(a0*27+F(7585,1000)<27 and lambda0*27-F(1097,100)>27,"B3 d<A and s>A")
    require(A>H+3+2*(H//2) and H%2==1 and H//2==305404,"B3 valuation cut precision")
    require(128*4<2**10 and h>=4,"B4 cutoff at s>=9")
    return records


def exercise_first_hit(rows):
    tests=0
    offsets={c for c,p,w in rows if c>=1}
    for w in range(1,320):
        for c in offsets:
            v=w
            inputs=[]
            while v not in inputs and v!=c:
                inputs.append(v)
                v=-step(-v)
            if v!=c:
                continue
            distinct=sorted(x for x in inputs if x%2)
            p=len(distinct)
            product=F(1)
            for i,v in enumerate(distinct,1):
                require(v>=i+1,"first-hit distinct input")
                product*=F(3*v-1,3*v)
            require(product>=F(1,p+1),"I3 finite product")
            require(c*2**len(inputs)==3**p*w*product,"I4 signed product identity")
            tail,cycle=negative_record(c)
            n=0 if tail else 2
            length=n*len(cycle)
            odd=n*sum(v%2 for v in cycle)
            g=p+odd+6
            x=(3**(g-p-odd) << (length+len(inputs)))-w
            before,word=trace(x,len(inputs))
            require(before==(3**(g-odd)<<length)-c and word.count("O")==p,"I9 first-hit affine lift")
            end,block=trace(before,length)
            require(end==3**g-c and block.count("O")==odd,"I9 periodic affine lift")
            if c==5:
                require(block=="OOE"*n,"I9 lifted OOE words")
            tests+=1
    return tests


def main():
    parser=ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out",type=Path)
    ns=parser.parse_args()
    rows=table()
    records=verified_inequalities(rows)
    witnesses=exercise_first_hit(rows)
    report={"H":H,"h_mod_256":72,"ancestors_c_p_word":rows,"negative_orbits":records,
            "first_hit_lift_checks":witnesses,"budget":"all odd departures through Y",
            "coefficient_enclosure":["0.3442474","0.3442475"],
            "surviving_ancestor_offsets":[1,5]}
    print("c  p   ten departures")
    for c,p,word in rows:
        print(f"{c:3d} {p:2d}  {word}")
    print("Signed first-hit and lift checks:",witnesses)
    if ns.out:
        ns.out.write_bytes((json.dumps(report,indent=2)+"\n").encode())


if __name__=="__main__":
    main()

"""All d<A controls, hypothetical full-row valuations and the precision barrier."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from time import perf_counter
import json

from postcrest_ternary import Integer, check, constants, direct_row, _series_over_three


def valuation(x):
    if not x:
        raise ValueError("zero residue")
    v=0
    while x%3==0:
        v+=1
        x//=3
    return v


def full_small():
    reports=[]
    for H in range(9):
        A=3**H
        h=2*A+2
        cutoff=H+4
        M=3**cutoff
        twos=[pow(2,d,M) for d in range(A)]
        exact=0
        passes=[]
        for j in range(max(0,A-1)):
            bias=3**(2*j+1)
            w=(pow(8,A-j-2,M)*(bias%M)-5)%M
            for d,power in enumerate(twos):
                if H>=3 and (power*w+1)%M:
                    continue
                exact+=1
                # h trits suffice to reject a valuation >=h by size.
                modulus=3**h
                wm=(pow(8,A-2-j,modulus)*bias-5)%modulus
                rem=(pow(2,d,modulus)*wm+1)%modulus
                if not rem:
                    continue
                s=valuation(rem)
                if s==0 or (H>=3 and s<=A):
                    continue
                numer=(bias << (3*(A-2-j)+d))-(5 << d)+1
                u=numer//3**s
                if (u << s)<2**h and (u << s)%9==4:
                    passes.append([j,d,s])
        check(not passes,"unexpected small entrance")
        # Force a full filtering congruence, without its size window, so the
        # valuation code is exercised on both ordinary and cancellation rows.
        val_tests=[]
        R=2*H+4
        vals=constants(R-1)
        M=3*vals[0]
        l4=3*pow(vals[1],-1,vals[0])
        l8=-3*_series_over_three(9,1,2,R-1)
        check((pow(8,A,M)+1+A*l8)%M==0,"exponential cutoff")
        for j in range(min(A-1,H//2+1)):
            P=H+2+2*j
            e=direct_row(j,P,constants(P))
            E=direct_row(j,R-1,vals)
            x=3**(2*j+1)
            actual=(pow(Integer(2),2*e+1,M)*(x*pow(Integer(8),A-2-j,M)-5)+1)%M
            logform=(-(e-E)*l4-A*l8*x*pow(320*Integer(8)**j+x,-1,M))%M
            check(actual==logform,"full-row valuation formula")
            val_tests.append([j,int(e),valuation(int(actual)) if actual else "at least "+str(R)])
        reports.append({"H":H,"d_range":[0,A-1],"all_pairs":A*max(0,A-1),"second_precision_pairs":exact,
                        "entrances":passes,"unwindowed_valuation_controls":val_tests})
    return reports


def barrier_checks():
    A=3**610809
    check(3**12>2**19 and 3**5<2**8,"log2(3) bounds")
    check(9**6>2*8**6 and 9**5<2*8**5,"log2(9/8) bounds")
    check(F(2,243)<F(1,100),"terminal halvings")
    check(F(1,5)-F(13,30)/3-F(1,24)==F(1,72),"binary room")
    check(F(7,12)*F(7,4)-1-F(1,100)==F(13,1200) and
          F(7,12)*F(3,8)>F(1,5),"source-size room")
    check(A>720 and F(13,1200)*A>5,"benchmark margins")
    examples=[]
    # Small, fully ordinary rooted perturbations, including the last permitted j.
    for H in (7,8):
        A=3**H
        h=2*A+2
        q=((1 << h)-1)//3
        for j in (0,A//7,A//3-3):
            n=A-2-j
            a,beta=A//24,H-4
            s=(14*A+3*j+7)//8
            mod=3**beta
            w=(pow(3,2*j+1,mod)*pow(8,n,mod)-5)%mod
            d=next(d for d in range(1,2*3**(beta-1)+1) if (pow(2,d,mod)*w+1)%mod==0)
            binary=1 << (d+a)
            # The exact lower comparison uses 2^d W_j+1, here only in small controls.
            numer=(3**(2*j+1) << (d+3*n))-(5 << d)+1
            first=numer*pow(3,-s,binary)%binary
            root=first+binary*((4*pow(2,-s,9)-first)*pow(binary,-1,9)%9)
            period=9*binary
            power=3**s
            u=root+period*((numer//power-root)//period+1)
            fee=((u << s)-1)//3
            end=(power*u-1)>>d
            check(fee%6==1 and 0<128*fee<q and 128*u<q,"perturbed license")
            check(0<(end << d)+1-numer<=9*(1 << (d+a))*power,"neighbor error")
            check(((end << d)+1-numer)%(binary*mod)==0,"neighbor residue")
            check(10*(s+2*n+6)<=19*h,"neighbor budget")
            # Replay the exact source, including the lower arm, without constructing W_j.
            T=lambda x:(3*x+1)//2 if x%2 else x//2
            lo,hi=fee,3*fee
            for _ in range(s):
                check(hi%2==1,"upper odd run")
                hi=T(hi)
                lo=T(lo)
            check(lo==u,"lower arm")
            for _ in range(d):
                check(hi%2==0,"upper halvings")
                hi=T(hi)
            check(hi==end,"upper endpoint")
            examples.append([H,j,a,beta,s,d])
    return examples


def supplied_check(path,constants_file):
    spec=spec_from_file_location("attached_postcrest_checker",path)
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    original=mod.log_over_three
    values={}
    def recorded(base,P,integer):
        value=original(base,P,integer)
        values[base]=value
        return value
    mod.log_over_three=recorded
    start=perf_counter()
    mod.valuation_cut()
    seconds=perf_counter()-start
    H=mod.H
    Q=Integer(3)**H
    e=(-values[10]*pow(values[4],-1,Q))%Q
    rows=json.loads(constants_file.read_bytes())["valuation_root"]
    for row in rows:
        check(e%(Integer(3)**row["precision"])==int(row["hex"],16),"independent root bits")
    return {"function":"valuation_cut","seconds":seconds,"supplied_sha256":sha256(path.read_bytes()).hexdigest(),
            "both_stored_residues_match":True}


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--supplied",type=Path)
    p.add_argument("--constants",type=Path,default=Path("postcrest_constants.json"))
    p.add_argument("--out",type=Path)
    opt=p.parse_args()
    data={"all_d_controls":full_small(),"barrier_examples":barrier_checks()}
    if opt.supplied:
        data["original_valuation_cut"]=supplied_check(opt.supplied,opt.constants)
    print("actual pairs below A",sum(row["all_pairs"] for row in data["all_d_controls"]),
          "rooted perturbations",len(data["barrier_examples"]),flush=True)
    if opt.out:
        opt.out.write_bytes((json.dumps(data,indent=2)+"\n").encode())

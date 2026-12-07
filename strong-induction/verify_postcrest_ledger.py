"""Independently check the published row bounds using n=j*k.

The producer uses n=(2*j+1)*k and split binary/five-adic CRT. This audit
uses a different logarithm identity, n=j*k, and direct integer division
by the full term denominator. The sample mode also tests direct powering.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

from rise_ternary_exact import Integer, _series_over_three, safety
from rise_log_table import divisors, factors
from postcrest_ternary import H, check, digest, max_e, verify_pow


def alternate_constants(P):
    Q=Integer(3)**P
    # -log(1-3/4)=log(4), and -log(1-9/10)=log(10).
    C=pow(_series_over_three(3,4,1,P),-1,Q)
    root=(-C*_series_over_three(9,10,2,P))%Q
    return Q,C,root


def direct(j,P,vals):
    Q,C,star=vals
    num=Integer(3)**(2*j+1)
    den=(Integer(320) << (3*j))+num
    # -log(1-x/(1+x))=log(1+x).
    return (star-C*_series_over_three(num,den,2*j+1,P))%Q


def setup(rows):
    primary,more=[],[]
    for j,rec in enumerate(rows):
        P,t,v=rec
        check(isinstance(t,int) and 0<t<=P and 0<v<3**t,"unexpected ledger type")
        if P==H+2:
            primary.append(j)
        elif P==H+18:
            more.append(j)
        else:
            raise ArithmeticError("unexpected stage")
    check(len(primary)+len(more)==305405,"missing rows")
    return primary,more


def certifies(exact,row,Q):
    P,t,v=row
    return exact*3**t>=v*Q


def independent_scan(P, rows, active, early_pass, verbose):
    Q,C,star=alternate_constants(P)
    start=perf_counter()
    bits=68
    width=1 << bits
    begin=256
    last_row=H//2
    div_guard=safety(P)
    kmax=(P+div_guard)//(2*begin+1)
    modulus=Q*3**div_guard
    lift=3**div_guard
    precision=bits+lift.bit_length()+4
    lower=[int((star << bits)//Q)]*(last_row+1)
    errors=[1]*(last_row+1)
    exact_low={}
    for j in active:
        if j<begin:
            exact_low[j]=direct(j,P,(Q,C,star))
    maximum=(P+div_guard)//2
    sparse=P!=H+2
    requests=defaultdict(list)
    if sparse:
        for j in active:
            if j>=begin:
                for k in range(1,(P+div_guard)//(2*j+1)+1):
                    requests[j*k].append(k)
    else:
        sp=factors(maximum)
    powers=[None]
    for k in range(1,kmax+1):
        v=0
        unit=k
        while unit%3==0:
            unit//=3
            v+=1
        den=k*Integer(320)**k
        coprime=den//(3**v)
        neg_inv=-pow(modulus,-1,coprime)
        powers.append((v,den << (precision-bits),coprime,neg_inv,lift*Integer(3)**(k-1)))
    # y=C*(9/8)^n modulo 3^(P+guard). 2*n>=guard makes the lift of C immaterial.
    y=C*Integer(9)**begin*pow(Integer(8),-begin,modulus)%modulus
    inv_mod_8=int(modulus%8)  # every odd residue squares to 1 modulo 8
    bulk=0
    for n in range(begin,maximum+1):
        if n>begin:
            full=9*y
            carry=(-int(full & 7)*inv_mod_8) & 7
            y=(full+carry*modulus)>>3
            if y>=modulus:
                y-=modulus
            if y>=modulus:
                y-=modulus
        ks=requests.get(n,()) if sparse else divisors(n,sp)
        if not ks:
            continue
        top=(y << precision)//modulus
        for k in ks:
            j=n//k
            if k>kmax or not begin<=j<=last_row:
                continue
            v,D,unit,neg,weight=powers[k]
            if 2*n+k-1-v>=P:
                continue
            carry=(y%unit)*neg%unit
            value=int((((carry << precision)+top)*weight)//D & (width-1))
            lower[j]=(lower[j]+(value if k%2==0 else -value-2))%(width)
            errors[j]+=2
            bulk+=1
        if verbose and n%50000==0:
            print("independent exponent",n,"of",maximum,"terms",bulk,"seconds",round(perf_counter()-start,1),flush=True)
    fallbacks=0
    cap=max_e(Integer(3)**H,0)
    cap_bottom=max_e(Integer(3)**H,H//2)
    # Use scaled integer divisions once per trit count, not a giant
    # multiplication per row. The cap scale is common throughout this stage.
    cut=(cap << bits)//Q
    cutbottom=(cap_bottom << bits)//Q
    check(cut==cutbottom,"different upper endpoints")
    for j in active:
        e=exact_low.get(j)
        if e is None and lower[j]+errors[j]<width:
            if j in early_pass:
                if lower[j]+errors[j]<=cut:
                    continue
            else:
                _,t,v=rows[j]
                if lower[j]*3**t>=v*width:
                    continue
        if e is None:
            e=direct(j,P,(Q,C,star))
            fallbacks+=1
        if j in early_pass:
            check(e<=max_e(Integer(3)**H,j),"false prefilter survivor")
        else:
            check(certifies(e,rows[j],Q),"invalid published lower endpoint")
    return {"P":P,"rows":len(active),"direct_low_rows":len(exact_low),"series_terms":bulk,
            "exact_fallbacks":fallbacks,"seconds":perf_counter()-start,"star_sha256_be":digest(star)}


def main():
    parser=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ledger",type=Path,default=Path("postcrest_entrances.json"))
    parser.add_argument("--constants",type=Path,default=Path("postcrest_constants.json"))
    parser.add_argument("--all",action="store_true")
    parser.add_argument("--out",type=Path)
    opt=parser.parse_args()
    start=perf_counter()
    raw=opt.ledger.read_bytes().replace(b"\r\n",b"\n")
    ledger=json.loads(raw)
    rows=ledger["rows"]
    early=json.loads(opt.constants.read_bytes())
    check(ledger["complete"] and not ledger["full_window_hits"],"incomplete ledger")
    const_bytes=opt.constants.read_bytes()
    check(sha256(const_bytes).hexdigest()==ledger["constants_file_sha256"] or
          sha256(const_bytes.replace(b"\r\n",b"\n")).hexdigest()==ledger["constants_file_sha256"],
          "constant file hash")
    for name,expected in ledger["code_sha256"].items():
        data=(Path(__file__).parent/name).read_bytes()
        check(sha256(data).hexdigest()==expected or sha256(data.replace(b"\r\n",b"\n")).hexdigest()==expected,
              "source hash "+name)
    first,more=setup(rows)
    check(more==ledger["first_stage_survivors"] and set(ledger["passed_precisions"])=={str(j) for j in more},
          "survivor membership")
    A=Integer(3)**H
    @lru_cache(maxsize=None)
    def required(P,t):
        return max_e(A,0)//(Integer(3)**(P-t))+1
    for j,(P,t,v) in enumerate(rows):
        check(v>=required(P,t),"row bound too small")
    q,C,star=alternate_constants(H+2)
    for rec in early["valuation_root"]:
        v=star%(Integer(3)**rec["precision"])
        check(bytes.fromhex(rec["hex"])==int(v).to_bytes((v.bit_length()+7)//8,"big")
              and digest(v)==rec["sha256_be"],"alternate valuation cut")
    check(2*(star%A)+1>=A>2*(star%(A//3))+1,"valuation bracket")
    check(10*pow(Integer(4),star%(Integer(3)**4096),Integer(3)**4097)%(Integer(3)**4097)==1,
          "root powering")
    samples=[]
    for P,which in ((H+2,[0,1,2,63,64,65]+[first[(len(first)-1)*i//18] for i in range(19)]),
                    (H+18,[more[(len(more)-1)*i//18] for i in range(19)])):
        vals=alternate_constants(P)
        for j in sorted(set(which)):
            e=direct(j,P,vals)
            check(certifies(e,rows[j],vals[0]) and verify_pow(j,e,4096),"cross-check")
            samples.append([j,P,digest(e)])
    report={"ledger_sha256":sha256(raw).hexdigest(),"structural_rows":len(rows),"exact_power_samples":samples}
    if opt.all:
        report["independent_scans"]=[
            independent_scan(H+2,rows,list(range(len(rows))),set(more),True),
            independent_scan(H+18,rows,more,set(),True)]
    report["seconds"]=perf_counter()-start
    if opt.out:
        opt.out.write_bytes((json.dumps(report,indent=2)+"\n").encode())
    print("verified",len(rows),"row bounds, all-word rows recomputed",opt.all,"seconds",report["seconds"],flush=True)


if __name__=="__main__":
    main()

"""Reproduce the finite two-block exclusion at H=610809.

Run --pilot before --scan. The JSON row arrays are indexed by j. A rejection
[P,t,v] means the least exponent residue modulo 3^P is >=v*3^(P-t),
strictly above the legal window. Higher-precision rows also record their
earlier passing precision(s). All rounding comparisons use integers.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter

from postcrest_filter import Powers, stream
from postcrest_ternary import (H,Integer,check,constants,digest,direct_row,max_e,
                               packed,safety,sparse_row,verify_pow,_series_over_three)

BITS = 80
BEGIN = 64


def write_json(path, data, pretty=False):
    if pretty:
        text = json.dumps(data,indent=2)
    else:
        text = json.dumps(data,separators=(",",":"))
    path.write_bytes((text+"\n").encode())


def filehash(path):
    return sha256(path.read_bytes()).hexdigest()


def pilot(dest):
    start = perf_counter()
    P = H+2
    values = constants(P)
    prep = perf_counter()
    powers = Powers(P,safety(P),BEGIN)
    samples = []
    for left in (10000,150000,300000,450000,600000):
        _,_,stats = stream(P,BEGIN,H//2,BITS,values,slices=[(left,left+2047)],powers=powers)
        samples.append({"first_product_index":left,"width":2048,**stats})
        print("sample",samples[-1],flush=True)
    # Budget two complete passes at twice the slowest observed sample
    # throughput, plus 20 minutes for exact low rows and survivor checks.
    maximum = max(row["seconds"] for row in samples)
    prediction = 4*(P+safety(P))*maximum/2048+1200+(prep-start)
    data = {"samples":samples,"wall_seconds":perf_counter()-start,"projection_seconds":prediction,
            "model":"four dense-pass equivalents at slowest sampled rate plus 1200 seconds"}
    write_json(dest,data,True)
    print("projected seconds",prediction,flush=True)
    return data


def small_tests():
    # Exhaust every (j,d) in the necessary integer size box. W is represented
    # only by modular powers, including the small controls. For H=1,2 use
    # the much wider d<=2h box since the large-H lower bounds are unnecessary.
    reports = []
    for small_H in range(9):
        A = 3**small_H
        h = 2*A+2
        P = small_H+2
        Q,C,star = constants(P)
        rows = max(0,A-1)
        filters = entrances = examined = 0
        # For a true entrance s<h, since 2^s*u<2^h. A modulus at least h
        # trits then determines s, or immediately rules it out. For the
        # common case the short valuation already gives 2^s*u>=2^h
        # from W_j>2^(3A-5). Only exceptional pairs need the longer modulus.
        probe = 2*small_H+8
        small_mod = 3**probe
        check(all(verify_pow(j,direct_row(j,P,(Q,C,star)),P)
                  for j in range(min(rows,small_H+10))),"low-precision discrete logs")
        dcap = (2*h if small_H <= 2 else int((16993*A+758499)//100000))
        twos = [pow(2,d,small_mod) for d in range(dcap+1)]
        for j in range(rows):
            wm = (3*pow(8,A-2-j,small_mod)*pow(9,j,small_mod)-5) % small_mod
            precision = P+2*j
            if 2*j <= small_H+2:
                full = direct_row(j,precision,constants(precision))
                y = 5*8**(j+2)+3*9**j
                target = 8**(j+2)
                ternary = 3**(precision+1)
                expected = [d for d in range(1,dcap+1,2) if (y*pow(2,d,ternary)-target)%ternary==0]
                from_class = [d for d in range(1,dcap+1,2) if (d//2-int(full))%(3**precision)==0]
                check(expected==from_class,"small full row")
                filters += len(expected)
            limit = dcap if small_H<=2 else (16993*(A-j)+758499)//100000
            for d in range(limit+1):
                examined += 1
                residue = (wm*twos[d]+1)%small_mod
                if residue:
                    nu = 0
                    while residue%3==0:
                        residue//=3
                        nu+=1
                    if nu==0:
                        continue
                    if small_H>=3 and nu <= A:
                        continue
                # Compare in the h-trit box before doing exact power/size
                # comparison in the tiny instances. No benchmark W is formed.
                modulus = 3**h
                v = (pow(2,d,modulus)*(3*pow(8,A-2-j,modulus)*pow(9,j,modulus)-5)+1)%modulus
                if v==0:
                    continue
                nu = 0
                while v%3==0:
                    v//=3
                    nu+=1
                if nu==0:
                    continue
                if small_H>=3:
                    # Collision at a large valuation must pass the row congruence.
                    den = 8**(j+2)
                    mod = 3**(P+2*j+1)
                    if nu >= P+2*j+1:
                        check(((5*den+3*9**j)*pow(2,d,mod)-den)%mod==0,"small reduction")
                # 2^s u < 2^h iff 2^d W+1 < 2^(h-s)*3^s.
                # Compute the numerator directly in these finite calibration
                # pairs, grouping all powers into its two additive terms.
                numer = (3**(2*j+1) << (3*(A-2-j)+d))-(5 << d)+1
                if numer < ((3**nu) << (h-nu)) and (pow(2,nu,9)*(numer//3**nu))%9==4:
                    entrances+=1
        reports.append({"H":small_H,"j_rows":rows,"pairs":examined,
                        "small_cut_rows_passing_congruence":filters,"proper_two_block_entrances":entrances})
    for P,begin,end in ((59,6,26),(111,6,48),(733,12,310)):
        vals = constants(P)
        lower,errors,_ = stream(P,begin,end,56,vals)
        selected = list(range(begin,end+1,7))
        sparse,se,_ = stream(P,begin,end,56,vals,selected=selected)
        for j in range(begin,end+1):
            exact = direct_row(j,P,vals)
            check((((exact<<56)-lower[j]*vals[0])%(vals[0]<<56))<=errors[j]*vals[0],"dense interval")
            if j in selected:
                check((sparse[j],se[j])==(lower[j],errors[j]),"sparse interval")
    return reports


def bound_from_fraction(numer,den,P,cap):
    for t in (6,12,24,40,64,80):
        t = min(t,P)
        digit = int(numer*(3**t)//den)
        if digit>cap[t]:
            return [P,t,digit]
    return None


def decide_stage(P,selected,ledger,passed,timings):
    values = constants(P)
    Q = values[0]
    A = Integer(3)**H
    cut = max_e(A,0)
    coarse = {min(t,P):int(cut*(3**min(t,P))//Q) for t in (6,12,24,40,64,80)}
    frac = 1 << BITS
    cut_top = int((cut << BITS)//Q)
    check(cut_top==(max_e(A,H//2)<<BITS)//Q,"row-dependent window needs finer comparison")
    dense = selected is None
    all_rows = range(H//2+1) if dense else selected
    x,errors,stats = stream(P,BEGIN,H//2,BITS,values,selected=selected,verbose=True)
    survivors = []
    direct_checks = []
    for j in all_rows:
        rejection = None
        if j<BEGIN:
            exact = direct_row(j,P,values)
            check(verify_pow(j,exact,128),"small row powering")
            if exact>max_e(A,j):
                rejection = bound_from_fraction(exact,Q,P,coarse) or [P,P,int(exact)]
            direct_checks.append([j,digest(exact)])
        elif x[j]+errors[j] < frac and x[j]>cut_top:
            rejection = bound_from_fraction(x[j],frac,P,coarse)
            if rejection is None:
                rejection = [P,-BITS,x[j]]
        elif x[j]+errors[j] <= cut_top:
            pass
        else:
            exact = sparse_row(j,P,values)
            check((((exact << BITS)-x[j]*Q)%(Q << BITS))<=errors[j]*Q,"boundary enclosure")
            if exact>max_e(A,j):
                rejection = bound_from_fraction(exact,Q,P,coarse) or [P,P,int(exact)]
        if rejection is None:
            survivors.append(j)
            passed.setdefault(j,[]).append(P)
        else:
            ledger[j] = rejection
    timings.append(dict(precision=P,rows=len(all_rows),survivors=len(survivors),**stats))
    print("stage",P,"rows",len(all_rows),"survivors",len(survivors),"sample",survivors[:20],flush=True)
    return survivors,direct_checks


def actual_valuation(j,e):
    # At a full filter hit, write 10*(1+x_j)*4^e=exp((e-E_j)*log4).
    # Also 8^A=-exp(A*log(-8)). Quadratic terms vanish at order 2H+4.
    precision = 2*H+4
    Q,C,star = constants(precision-1)
    M = 3*Q
    root = direct_row(j,precision-1,(Q,C,star))
    log4 = 3*pow(C,-1,Q)
    log8neg = (-3*_series_over_three(9,1,2,precision-1)) % M
    num = Integer(3)**(2*j+1)
    denominator = (Integer(320) << (3*j))+num
    delta = (e-root) % Q
    check(delta%(Integer(3)**(H+2+2*j))==0,"false full filter residue")
    modval = (-delta*log4-(Integer(3)**H)*log8neg*num*pow(denominator,-1,M)) % M
    if not modval:
        return precision,True
    lo,hi=0,precision
    while lo+1<hi:
        mid=(lo+hi)//2
        if modval%(Integer(3)**mid)==0:
            lo=mid
        else:
            hi=mid
    return lo,False


def run(out,pilot_file,constants_file):
    wall = perf_counter()
    predicted = json.loads(pilot_file.read_bytes())
    check(predicted["projection_seconds"] <= 86400,"24-hour stop")
    early = json.loads(constants_file.read_bytes())
    check(early["H"]==H and all(not x["survives"] for x in early["rows"]),"required early result")
    small = small_tests()
    ledger = [None]*(1+H//2)
    passed = {}
    timings = []
    p0=H+2
    candidates,early_checks=decide_stage(p0,None,ledger,passed,timings)
    first=candidates.copy()
    sparse = [j for j in candidates if 2*j>=16]
    short = [j for j in candidates if 2*j<16]
    if sparse:
        sparse,_=decide_stage(p0+16,sparse,ledger,passed,timings)
    remaining=[]
    for j in short+sparse:
        P=p0+2*j
        vals=constants(P)
        root=direct_row(j,P,vals)
        cap=max_e(Integer(3)**H,j)
        if root>cap:
            coarse={min(t,P):int(cap*3**min(t,P)//vals[0]) for t in (6,12,24,40,64,80)}
            ledger[j]=bound_from_fraction(root,vals[0],P,coarse) or [P,P,int(root)]
            continue
        e=int(root)
        nu,stop=actual_valuation(j,e)
        remaining.append({"j":j,"P":P,"e_hex":packed(e).hex(),"nu":nu,"unresolved":stop})
        ledger[j]=[P,"full",nu]
        if stop:
            print("valuation stop",j,nu,flush=True)
            break
        check(nu*10**9 < 17095*(100000*(Integer(3)**H+2*e+1)+16993*j)-10970000000,
              "valuation passed size; explicit cofactor needs examination")
    base=Path(__file__).resolve().parent
    files=("check_postcrest_entrances.py","postcrest_ternary.py","postcrest_filter.py",
           "rise_ternary_exact.py","rise_log_table.py","check_postcrest_reduction.py")
    result={"H":H,"command":"python -B -u check_postcrest_entrances.py --scan --pilot-file postcrest_pilot.json --constants-file postcrest_constants.json --out postcrest_entrances.json",
            "row_schema":"array index j; [precision,t,v] gives E_j mod 3^precision >= v*3^(precision-t), or v*3^precision/2^(-t) for t<0; [precision,full,nu] records a full-window hit",
            "row_count":len(ledger),"rows":ledger,"stages":timings,"first_stage_survivors":first,
            "passed_precisions":passed,"full_window_hits":remaining,"early_direct_hashes":early_checks,
            "constants_file_sha256":filehash(constants_file),"C_and_star_sha256_be":[early["C_sha256_be"],early["star_sha256_be"]],
            "code_sha256":{name:filehash(base/name) for name in files if (base/name).exists()},
            "pilot":predicted,"small_controls":small,"wall_seconds":perf_counter()-wall,
            "complete":all(z is not None for z in ledger) and not any(z["unresolved"] for z in remaining)}
    write_json(out,result)
    print("finished",result["complete"],result["wall_seconds"],"full hits",remaining,"sha256",filehash(out),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pilot",action="store_true")
    mode.add_argument("--scan",action="store_true")
    mode.add_argument("--small",action="store_true")
    parser.add_argument("--pilot-file",type=Path,default=Path("postcrest_pilot.json"))
    parser.add_argument("--constants-file",type=Path,default=Path("postcrest_constants.json"))
    parser.add_argument("--out",type=Path,default=Path("postcrest_entrances.json"))
    args=parser.parse_args()
    if args.pilot:
        pilot(args.pilot_file)
    elif args.small:
        print(json.dumps(small_tests(),indent=2))
    else:
        run(args.out,args.pilot_file,args.constants_file)

"""Independently replay the unit words, CRT, remaining descent words and box cuts.

Run Python 3 check_unit32_band.py beside the previous cutoff and band sources.
Optionally pass the path of the submitted crossing_unit_32.py to compare literals.
"""
from argparse import ArgumentParser
import ast
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd,lcm
from pathlib import Path
import re

from check_cutoff_64 import load_rows,require


MOVES={"D":(2,0,1),"H":(1,0,2),"O":(3,1,2),"I":(2,-1,3),"C":(3,0,1)}
HOLES=((1296,511),(3888,2239))
Z_CLASSES=((1944,767),(5832,3359))
SEED=170104802088467522650111
PERIOD=2**57*3**37
ATTACHED_SHA="173266b074bb58eaeb54b6c17d8c83ac2b9597c8f80387facede78fa5c68726f"


def input_rows(path):
    nodes=ast.parse(path.read_bytes()).body
    values={x.targets[0].id:ast.literal_eval(x.value) for x in nodes if isinstance(x,ast.Assign)
            and len(x.targets)==1 and isinstance(x.targets[0],ast.Name) and x.targets[0].id in {"ROWS","HOLES"}}
    require(tuple(values["HOLES"])==HOLES,"exception data differ")
    return sorted((m,r,w) for m,reps,w in values["ROWS"] for r in reps)


def lines(m,r,word):
    # Compose the whole forward word first, then solve for its starting line.
    A,E,D=1,0,1
    for char in word:
        a,c,d=MOVES[char]
        A,E,D=a*A,a*E+c*D,d*D
    base,rem=divmod(D*r-E,A)
    slope,tail=divmod(D*m,A)
    require(rem==tail==0,("fractional source",m,r))
    result=[(base,slope)]
    for char in word:
        a,c,d=MOVES[char]
        if char in ("H","O"):
            require(slope%2==0 and base%2==int(char=="O"),("parity",char,base,slope))
        if char=="I":require(base%3==2 and slope%3==0,"odd inverse")
        if char=="C":require(base%6==1 and slope%6==0,"tripling license")
        base,rem=divmod(a*base+c,d)
        slope,tail=divmod(a*slope,d)
        require(rem==tail==0,"fractional forward edge")
        result.append((base,slope))
    require(result[-1]==(r,m),"wrong endpoint")
    return result


def unit_audit(rows,older):
    period=lcm(*(m for m,_,_ in rows),*(m for m,_ in HOLES))
    owners=bytearray(period)
    cofactor=Fraction(0); height=Fraction(1)
    for m,r in [(m,r) for m,r,_ in rows]+list(HOLES):
        require(m%3==0 and r%3 and 2<=r<=m+1,"noncanonical row")
        for j in range(r%m,period,m):
            require(not owners[j],"overlapping unit rows")
            owners[j]=1
    require(all(bool(flag)==(x%3!=0) for x,flag in enumerate(owners)),"unit partition")
    for m,r,word in rows:
        v=lines(m,r,word)
        a,b=v[0]
        require(0<a<r and 0<b<=m and a%3 and b%3==0,"unit source fails")
        for j,(a,b) in enumerate(v):
            require(a>0 and b>0,"nonpositive vertex")
            ratio=max(Fraction(a,r),Fraction(b,m))
            height=max(height,ratio)
            if j<len(word) and word[j]=="C":cofactor=max(cofactor,ratio)
    old={(w.stride,w.rep,w.word) for w in older}
    out=(len(rows),len(set(rows)&old),period,sum(len(w) for m,r,w in rows),
         sum(w.count("C") for m,r,w in rows),cofactor,height)
    require(out==(298,273,139968,1497,98,Fraction(2719,95),Fraction(242756,295)),out)
    return out


def crt(m,r,h,z):
    g=gcd(m,h)
    if (z-r)%g:return None
    k=((z-r)//g*pow(m//g,-1,h//g))%(h//g)
    mod=lcm(m,h)
    return mod,(r+m*k)%mod


def old_gaps(path):
    text=path.read_text(encoding="utf8").split("def gaps :",1)[1].split("]",1)[0]
    result=[(int(m),int(r)) for m,r in re.findall(r"\((\d+),(\d+)\)",text)]
    require(len(result)==31,"prior gap count")
    return result


def intersections(gaps):
    return [u for m,r in Z_CLASSES for h,z in gaps if (u:=crt(m,r,h,z)) is not None]


def small_route(n,old):
    if n==1:return [],[1]
    matches=[w for w in old if n>=w.rep and (n-w.rep)%w.stride==0]
    require(len(matches)==1,"442 partition")
    row=matches[0]
    j=(n-row.rep)//row.stride
    path=[a+b*j for a,b in lines(row.stride,row.rep,row.word)]
    prefix,states=small_route(path[0],old)
    return prefix+list(row.word),states+path[1:]


def descent_row(m,r,reason,word,gaps,charge):
    v=lines(m,r,word)
    a,b=v[0]
    if reason=="smaller":
        require(0<a<r and 0<b<=m and a%3 and b%3==0,"smaller unit")
    elif reason=="442":
        require(29089*a<=32*511*r and 29089*b<=32*511*m,"442 source")
    else:
        require(reason=="732" and a>=4096 and a%3==2 and b%3==0,"732 header")
        require(2*a<=3*r+1 and 2*b<=3*m,"732 height")
        require(all(crt(b,a,M,R) is None for M,R in gaps),"732 source in a gap")
    for j,(a,b) in enumerate(v):
        require(0<a<=512*(3*r+1) and 0<b<=1536*m,"fixed box")
        if j<len(word) and word[j]=="C":
            require(a<=charge*r+52 and b<=charge*m,"fixed license")


def partition(root,rows,gaps):
    for i,(M,R) in enumerate(root):
        chosen=[(m,r) for k,m,r,*_ in rows+gaps if k==i]
        require(all(m%M==0 and r%M==R and 0<=r<m for m,r in chosen),"wrong refinement")
        require(all(crt(m,r,v,z) is None for (m,r),(v,z) in combinations(chosen,2)),"refinement overlap")
        require(sum((Fraction(M,m) for m,_ in chosen),Fraction(0))==1,"refinement gap")


def reverse_cut(seed,period,height=1600,charge_num=65,charge_den=2,offset=0):
    # Labels are (value at the seed, increment per period), in integers.
    todo=deque([(seed,period)])
    cone={(seed,period)}
    triples=0
    outside=set()
    while todo:
        a,b=todo.popleft()
        require(a>=seed and b>=period and b%18==0,"lower bound or unstable residue")
        edges=[(2*a,2*b), ((3*a+1)//2,3*b//2) if a%2 else (a//2,b//2)]
        if a%3==2:edges.append(((2*a-1)//3,2*b//3))
        if a%18==3:
            if charge_den*(a//3)<=charge_num*seed+offset:
                edges.append((a//3,b//3));triples+=1
            else:require(charge_den*(b//3)>=charge_num*period,"unstable tripling boundary")
        for x,d in edges:
            if x>height*seed:
                require(d>=height*period,"unstable height boundary")
                outside.add((x,d))
            elif (x,d) not in cone:
                cone.add((x,d));todo.append((x,d))
    return len(cone),triples,len(outside)


def scalar_cut(q,B,n):
    # Check both discovery and closure at the actual requested cap.
    def incoming(x):
        z=[2*x,(3*x+1)//2 if x%2 else x//2]
        if x%3==2:z.append((2*x-1)//3)
        if x%18==3 and x//3<q:z.append(x//3)
        return [v for v in z if 1<=v<=B]
    cone={n};todo=[n]
    while todo:
        for y in incoming(todo.pop()):
            if y not in cone:cone.add(y);todo.append(y)
    require(min(cone)==n and all(y in cone for x in cone for y in incoming(x)),"inexact cut")
    return len(cone)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("attachment",type=Path,nargs="?")
    p.add_argument("--dir",type=Path,default=Path(__file__).resolve().parent)
    a=p.parse_args(); root=a.dir
    data=json.loads((root/"unit32_certificates.json").read_text())
    rows=sorted(tuple(x) for x in data["input"])
    if a.attachment:
        require(input_rows(a.attachment)==rows,"different attachment")
        digest=sha256(a.attachment.read_bytes()).hexdigest()
        print("Input SHA-256",digest,"(original bytes)" if digest==ATTACHED_SHA else "(same literal rows)")
    old=load_rows(root/"CollatzCutoff64.lean")
    print("Unit audit",unit_audit(rows,old))
    direct=data["direct"]
    partition(HOLES,direct,[])
    all_rows=rows+[(m,r,w) for _,m,r,reason,w in direct]
    maxh=Fraction(1); maxadd=-10**10
    for m,r,w in all_rows:
        path=lines(m,r,w)
        u,v=path[0]
        require(0<u<r and 0<v<=m and u%3!=0 and v%3==0,"direct unit descent")
        for x,z in path:
            require(x>0 and z>0,"positive line")
            maxh=max(maxh,Fraction(x,r),Fraction(z,m))
        for ch,(x,z) in zip(w,path):
            if ch=="C":
                require(z<=36*m,"direct fee slope")
                maxadd=max(maxadd,x-36*r)
    require((len(direct),len(all_rows),maxh,maxadd)==(74,372,Fraction(4021892,3103),31),"direct bound")
    print("Complete unit bank",len(all_rows),"peak",maxh,"maximum base excess over 36n",maxadd)
    gaps=old_gaps(root/"CollatzNextBandRows.lean")
    both=intersections(gaps)
    print("CRT intersections (Z)",both)
    roots=[(2*m//3,(2*r-1)//3) for m,r in both]
    require(roots==list(map(tuple,data["roots_n"])) and both==list(map(tuple,data["roots_z"])),"root labels differ")
    for z in (767,2711,3359):
        word,vertices=small_route(z,old)
        charges=[x for letter,x in zip(word,vertices) if letter=="C"]
        require(max(charges,default=0)<349525 and max(vertices)<=1024*z,"small Z")
        print("Small Z, edges, maximum cofactor, peak",z,len(word),max(charges,default=0),max(vertices))
    for name,bank in data["refinements"].items():
        charge=Fraction(name)
        for i,m,r,reason,word in bank["rows"]:descent_row(m,r,reason,word,gaps,charge)
        partition(roots,bank["rows"],bank["gaps"])
        print("Charge, words, exact residual classes",name,len(bank["rows"]),len(bank["gaps"]))
        if name=="36":
            require(not bank["gaps"],"incomplete lower-band cover")
            charges=[(a-36*r,b-36*m) for _,m,r,_,word in bank["rows"]
                     for ch,(a,b) in zip(word,lines(m,r,word)) if ch=="C"]
            require(max(x for x,_ in charges)==31 and max(y for _,y in charges)<=0,"sharp charge")
            print("All extra triplings in this full cover are at most 36n+31.")
    q=((1<<164)-1)//3;R=(q+127)//128
    for i,n,m,height,num,den,off in data["cuts"]:
        h,r=roots[i];require(n%h==r and m%h==0,"cut lift misses class")
        check=reverse_cut(n,m,height,num,den,off)
        P=4*R-3-(4*R-3-n)%m;Y=(3*P+1)//2
        require(P>=n and 3*(1<<156)+2<=Y<=6*R-4 and 32*P+53<=q,"H=4 band")
        require(1024*Y<=height*P and den*(q-1)<=num*P+off,"H=4 cut bounds")
        print("Cut row, seed, period, (vertices, triple arcs, boundary), H=4 size",i+1,n,m,check,scalar_cut(q,1024*Y,P))
    P=4*R-3-(4*R-3-SEED)%PERIOD
    Y=(3*P+1)//2
    require(3*(1<<156)+2<=Y<=6*R-4 and 32*P<=q-53 and 2*q<=65*P,"H=4 arithmetic")
    print("H=4 synthetic P,Y and component size",P,Y,scalar_cut(q,1024*Y,P))


if __name__=="__main__":main()

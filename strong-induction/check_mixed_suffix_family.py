"""Exhaust the final reverse choices of a long ordinary suffix to 5.

Starting before its final m inverse odd steps, enumerate every completion
with exactly m odd steps and at most R total shortcuts. The ordinary source
of each such suffix is an integer. The translated residue determines the
prefix test. A residue zero modulo three excludes all proper prefixes.
The direct-upper-arm count records integral cofactors congruent to 1 modulo
6 before the size check. Each such cofactor in the supplied benchmark exceeds q.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
from check_mixed_visitors import require,profile
from check_mixed_prefixes import H,J,anchor,prefix_floor,small_window,large_window


def family(stem,odd_steps=12,limit=48,k=64,d_limit=1<<64):
    info=json.loads(stem.with_suffix('.json').read_bytes())
    word=stem.with_suffix('.word').read_bytes()
    c=int(stem.with_suffix('.hex').read_bytes(),16)
    tail=word[-odd_steps:];n=J+1
    require(len(word)==n and odd_steps<=limit and len(tail)==odd_steps,'bad suffix extent')
    c0,used=profile(c,sum(tail));require(used==odd_steps,'ordinary stem')
    t0=info['t']-sum(tail)
    # All candidate small cores are positive since they are inverse images
    # of an odd positive integer and each intermediate inverse is integral.
    floor=prefix_floor(t0+odd_steps,n)
    require(floor>=k+1 and (d_limit+1)//2<3**k,'insufficient ternary precision')
    modulus=3**(k+1)
    w0=anchor(c0,t0,n-odd_steps,k+1+odd_steps)
    z0=c0%3**(odd_steps+1)
    total=dead=0;possible=[];costs={};c_units=0
    best=None;eligible_direct=0
    def visit(z,w,r,m,path):
        nonlocal total,dead,c_units,best,eligible_direct
        if m==odd_steps:
            total+=1;costs[r]=costs.get(r,0)+1
            c_units+=int(z%3!=0)
            if w%3==0:
                dead+=1;return
            # Attempt the literal upper connection 3b --O^s--> W. Last odd
            # run need not be maximal. Integrality of b forces s=v3(W+1).
            residue=(w+1)%modulus
            require(residue!=0,'need more precision for the direct prefix')
            s=0
            while residue%3==0:
                residue//=3;s+=1
            require(s+2<=k+1,'need two unit trits')
            if s and pow(2,s,9)*(residue%9)%9==4:
                eligible_direct+=1
                if best is None or s>best['s']:
                    best={'s':s,'inverse_choices':list(path),'completion_clock':r,
                          'whole_suffix_clock':t0+r,'unit_mod9':residue%9}
            test=large_window if k>64 else small_window
            for ell,d in test(w%modulus,k,d_limit):
                possible.append((list(path),ell,d))
            return
        if z%3==0:return
        require(z%3==w%3,'ordinary and translated inverse disagree before the cut')
        room=limit-r-(odd_steps-m-1)
        for j in range(1 if z%3==2 else 2,room+1,2):
            visit(((z<<j)-1)//3,((w<<j)-1)//3,r+j,m+1,path+(j,))
    visit(z0,w0,0,0,())
    if best is not None:
        # Even b=q cannot suffice: 3q+1=4(D+1)<=8D and every X is
        # strictly larger than 2^(t0+odd_steps+1)*U.
        s=best['s']
        require((1<<(t0+odd_steps+s-2))>=3**(J+s),'direct cofactor size still undecided')
    return {'stem':stem.name,'ordinary_parent_clock':t0,'remaining_odds':odd_steps,
            'remaining_clock_cap':limit,'completed_words':total,'ordinary_source_units':c_units,
            'translated_multiples_of_3':dead,'translated_units':total-dead,
            'min_required_prefix_odds':floor,'d_cap':d_limit,'ternary_precision':k,
            'integral_eligible_direct_upper_arms':eligible_direct,'largest_direct_run':best,
            'possible_candidates':possible,'completion_counts_by_clock':costs}


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('stems',type=Path,nargs='+');ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--remaining',type=int,default=12);ap.add_argument('--cap',type=int,default=48)
    ap.add_argument('--trits',type=int,default=64);ap.add_argument('--d-bits',type=int,default=64)
    args=ap.parse_args();rows=[]
    for stem in args.stems:
        row=family(stem,args.remaining,args.cap,args.trits,1<<args.d_bits);rows.append(row)
        print(stem,len(row['possible_candidates']),row['completed_words'],row['translated_units'],flush=True)
    args.out.write_bytes((json.dumps(rows,indent=2)+'\n').encode())

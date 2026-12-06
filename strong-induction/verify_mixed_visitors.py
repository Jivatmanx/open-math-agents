"""Replay the certificate for paths to the first upper rise at H=610809.

Default: repeat the exhaustive H=2 control, regenerate and check all three
actual suffixes, and check the recorded thresholds and first-hit champions.
--census independently rebuilds both full positive-integer first-hit tables.
--search repeats the periodic and logarithm exclusions and both last-twelve
surveys. The latter can use python-flint for faster integer arithmetic.
"""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import json

from check_mixed_visitors import (step,calibration,backwards,audit_word,
                                  census,benchmark_bounds,require,hexhash)
from check_mixed_prefixes import run,prefix_control,small_window,large_window,connected_oversize
from check_mixed_suffix_family import family
from check_mixed_periods import row as lattice_row


def read(path):return json.loads(path.read_bytes())
def canonical(x):return json.loads(json.dumps(x))


def full_control():
    q=349525
    rise=set()
    for e in (19,20):
        x=(1<<e)-1
        for a in range(e+1):rise.add(x);x=step(x)
    hits=[]
    for b in range(1,q,6):
        x=3*b;first=None
        for t in range(10000):
            if x in rise and first is None:first=(b,t,x)
            if x==1:break
            x=step(x)
        else:raise ArithmeticError('calibration replay did not terminate')
        if first:hits.append(first)
    require(hits==[(153253,22,1572863)],'full positive control')


def main():
    p=ArgumentParser(description=__doc__.splitlines()[0]);p.add_argument('--census',action='store_true')
    p.add_argument('--search',action='store_true');p.add_argument('--cache',type=Path,default=Path('mixed-cache'))
    a=p.parse_args();base=Path(__file__).resolve().parent
    stems=[base/'MixedSuffixExamples'/('mixed-'+s) for s in ('greedy','roll7','roll10')]
    records=read(base/'mixed_first_hit_profiles.json')
    require(calibration()==records['positive_control'],'positive control identities')
    require(canonical(prefix_control())==records['reverse_recovered_control'],'reverse positive control')
    full_control()
    require(all(sorted(small_window(x,15,10000))==sorted(large_window(x,15,10000))
                for x in range(1,300)),'independent logarithm tests')
    for pair in records['records']:
        r=pair['first_hits'];require(benchmark_bounds(r)==pair['bounds'],'finite arithmetic threshold')
        for key,profile_key in [('first_odd_record','first_record_profile'),('first_minimizer','minimizer_profile')]:
            t,o=r[profile_key];x=r[key];y=0
            for _ in range(t):
                require(x!=1,'earlier first hit');y+=x%2;x=step(x)
            require(x==1 and y==o,'champion profile')
        if a.census:
            computed=census(r['limit'])
            require(all(v==r[k] for k,v in computed.items()),'first-hit census')
    for stem in stems:
        s=read(stem.with_suffix('.json'));c,t,w=backwards(s['count'],s['look'],s['max_j'],s['late'])
        require(t==s['t'] and hexhash(c)==s['c_hex_sha256'] and sha256(w).hexdigest()==s['word_sha256'],'regenerated suffix')
        require(w==stem.with_suffix('.word').read_bytes() and c==int(stem.with_suffix('.hex').read_bytes(),16),'stored suffix')
        require(audit_word(c,w)==(t,s['count']),'forward parity certificate')
    if a.search:
        stem=stems[-1];info=read(stem.with_suffix('.json'));c=int(stem.with_suffix('.hex').read_bytes(),16)
        near,d=connected_oversize(c,info['t'])
        require(near==read(base/'mixed_attaching_count.json') and
                format(d,'x').encode('ascii')==(base/'mixed_attaching_d.hex').read_bytes(),'actual over-size upper connection')
        prefix=canonical(run(stems,10,32,a.cache))
        require(prefix==read(base/'mixed_prefix_results.json'),'complete prefix windows')
        for file,k,exponent in [('mixed_suffix_family.json',64,64),('mixed_suffix_family_1024.json',680,1024)]:
            result=canonical([family(s,12,48,k,1<<exponent) for s in stems])
            require(result==read(base/file),'last-twelve family')
        for entry in read(base/'mixed_period_certificates.json'):
            stem=base/'MixedSuffixExamples'/entry['stem'];s=read(stem.with_suffix('.json'))
            c=int(stem.with_suffix('.hex').read_bytes(),16);f=entry['prefix_odds_floor']
            for cert in entry['rows']:
                require(lattice_row(c,s['t'],cert['trits'],f)==cert,'periodic-prefix certificate')
    print('All requested mixed-visitor checks passed. Full census:',a.census,'full searches:',a.search)


if __name__=='__main__':main()

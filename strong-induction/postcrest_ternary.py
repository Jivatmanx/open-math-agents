"""Exact ternary constants and row filters for the post-crest OOE chain."""
from hashlib import sha256
from pathlib import Path
from time import perf_counter
import json

from rise_ternary_exact import Integer, _series_over_three, reciprocal, safety

H = 610809


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def packed(x):
    x = int(x)
    return x.to_bytes(max(1,(x.bit_length()+7)//8), "big")


def digest(x):
    return sha256(packed(x)).hexdigest()


def max_e(A, j):
    # 200000 e < 16993 (A-j) + 658500 is the strict rational window.
    return (16993*(A-j)+658499)//200000


def constants(P):
    M = Integer(3)**P
    C = reciprocal(P)
    # _series_over_three(-9,1,2,P) is -log(10)/3.
    star = (_series_over_three(-9,1,2,P)*C) % M
    return M, C, star


def direct_row(j, P, values=None):
    M, C, star = constants(P) if values is None else values
    a = 2*j+1
    if a-1 >= P:
        return star
    num = -(Integer(3)**a)
    den = Integer(320) << (3*j)
    return (star+C*_series_over_three(num,den,a,P)) % M


def sparse_row(j, P, values):
    """Evaluate the nonzero powers separately after removing their known trits."""
    Q,C,star = values
    a = 2*j+1
    if a <= 64:
        return direct_row(j,P,values)
    total = star
    for k in range(1,(P+safety(P)+1)//a+1):
        unit = k
        order = 0
        while unit % 3 == 0:
            unit //= 3
            order += 1
        exponent = a*k-1-order
        if exponent >= P:
            continue
        modulus = Integer(3)**(P-exponent)
        # Divide first by the small odd unit, then by a binary power.
        value = C % modulus
        divisor = Integer(5)**k*unit
        if divisor != 1:
            carry = (-value*pow(modulus,-1,divisor)) % divisor
            value = (value+carry*modulus)//divisor
        bits = (3*j+6)*k
        if bits > modulus.bit_length()//3:
            value = value*pow((modulus+1)//2,bits,modulus) % modulus
        else:
            binary = Integer(1) << bits
            carry = (-value*pow(modulus,-1,binary)) % binary
            value = (value+carry*modulus) >> bits
        term = value*(Q//modulus)
        total += -term if k % 2 else term
    return total % Q


def verify_pow(j, e, precision):
    M = Integer(3)**(precision+1)
    # 4^e*10*(1+x_j)=1 modulo 3^(precision+1).
    denominator = (320*pow(Integer(8),j,M)) % M
    numerator = 10*(denominator+pow(Integer(3),2*j+1,M))
    return (numerator*pow(Integer(4),e % (M//3),M)-denominator) % M == 0


def prepare(outdir, H=H):
    start = perf_counter()
    P = H+2
    M,C,star = constants(P)
    const_time = perf_counter()-start
    A = M//9
    rows = []
    for p in (H,H-1):
        v = star % (Integer(3)**p)
        rows.append({"precision":p,"hex":packed(v).hex(),"sha256_be":digest(v)})
    lo,hi = (star%(A//3)), (star % A)
    check(2*hi+1 >= A and 2*lo+1 < A, "valuation cut")
    for n in (128,1024,4096):
        power = Integer(3)**n
        check((10*pow(Integer(4),star % power,3*power)-1) % (3*power)==0,"direct root")
    seed_time = perf_counter()-start
    data = {"H":H,"precision":P,"valuation_root":rows,
            "C_sha256_be":digest(C),"star_sha256_be":digest(star),
            "constants_seconds":const_time,"valuation_and_pow_seconds":seed_time,"rows":[]}
    for j in (0,1,2):
        begin = perf_counter()
        value = direct_row(j,P,(M,C,star))
        check(verify_pow(j,value,4096),"row powering")
        top = int(3**12*value//M)
        data["rows"].append({"j":j,"precision":P,"leading_12_trits_as_integer":top,
                             "survives":bool(value<=max_e(A,j)),"root_sha256_be":digest(value),
                             "seconds":perf_counter()-begin})
        print("row",j,data["rows"][-1],flush=True)
    outdir.mkdir(parents=True,exist_ok=True)
    (outdir/"postcrest_constants.json").write_bytes((json.dumps(data,indent=2)+"\n").encode())
    return data


if __name__ == "__main__":
    from argparse import ArgumentParser
    p = ArgumentParser()
    p.add_argument("--early",required=True,type=Path)
    opts = p.parse_args()
    prepare(opts.early)

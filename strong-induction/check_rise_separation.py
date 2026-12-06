"""Replay the two-rise separation and later license using exact integers.

The H=3 all-clock control uses Oliveira e Silva's external first-descent
record list. The largest record below 2^56 is 886. Pass --records with the
original t1.txt.gz to verify the two bracketing records. The multiplier
arguments and normalized meeting do not use that external input.
"""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path


def require(value, message):
    if not value:
        raise ArithmeticError(message)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def profile(x, clocks):
    letters = []
    for _ in range(clocks):
        letters.append("O" if x % 2 else "E")
        x = step(x)
    return x, letters.count("O"), "".join(letters)


def first_hit(x):
    odds = clock = 0
    while x > 1:
        odds += x % 2
        x = step(x)
        clock += 1
        require(clock < 10000, "first-hit replay did not finish")
    return clock, odds


def first_drop(x):
    y, t = x, 0
    while y >= x:
        y = step(y)
        t += 1
        require(t < 2000, "record did not descend")
    return t


def record_table(path):
    rows = []
    for line in gzip.decompress(path.read_bytes()).decode("utf-8").splitlines():
        columns = line.split()
        if len(columns) == 4 and all(col.isdecimal() for col in columns):
            rows.append(tuple(map(int, columns[:2])))
    below = [row for row in rows if row[0] < 2**56]
    adjacent = [below[-1], rows[len(below)]]
    require(adjacent == [(1008932249296231,886), (118303688851791519,902)], "record bracket")
    require(all(first_drop(x) == t for x,t in adjacent), "record failed direct replay")
    return adjacent


def ascents(h):
    return {(3**a << (e-a))-1 for e in (h-1,h) for a in range(e+1)}


def automatic(h):
    threshold = (1 << h)-1
    A, q = threshold//2, threshold//3
    return {A, step(A), 2*A, 2*q-1, (8*q-5)//3}


class Ancestors:
    """Find the last state strictly below the threshold on each excursion.

    Enumerate odd counts first, then the feasible binary clocks. The width
    k/3 is safe here because the first-descent bound is tiny relative to
    every possible departure state.
    """
    def __init__(self, threshold, cap):
        self.threshold = threshold
        self.cap = cap
        self.minimum = (2*threshold+1)//3
        require(cap*(cap+1) < 3*self.minimum, "increase the interval allowance")
        self.powers = [3**k for k in range(cap+1)]
        self.inside, self.expanded = set(), set()
        self.pending = deque()
        self.rows = self.trials = 0

    def add_small(self, x):
        if x not in self.inside:
            self.inside.add(x)
            self.pending.append(x)

    def last_small(self, y):
        if y < self.threshold:
            self.add_small(y)
            return
        if y in self.expanded or y % 3 == 0:
            return
        self.expanded.add(y)
        for odds in range(1, self.cap+1):
            power = self.powers[odds]
            # y*2^clock >= minimum*3^odds, and clock >= odds.
            least_factor = (self.minimum*power+y-1)//y
            clock = max(odds, (least_factor-1).bit_length())
            scaled = y << clock
            while clock <= self.cap and scaled < (self.threshold+odds+1)*power:
                self.rows += 1
                top = scaled//power
                lo, hi = max(self.minimum, top-odds//3), min(self.threshold-1, top)
                for start in range(lo | 1, hi+1, 2):
                    if start in self.inside:
                        continue
                    self.trials += 1
                    x = start
                    for _ in range(clock):
                        x = step(x)
                        if x < self.threshold:
                            break
                    else:
                        if x == y:
                            self.add_small(start)
                clock += 1
                scaled *= 2

    def close(self, targets):
        for y in sorted(set(targets)):
            self.last_small(y)
        while self.pending:
            y = self.pending.popleft()
            if y % 3 == 2:
                self.add_small((2*y-1)//3)
            self.last_small(2*y)
        return set(self.inside)


def direct_ancestors(h):
    targets = ascents(h)
    bound = (1 << h)-1
    result = bytearray(bound)
    for seed in range(2, bound):
        x = seed
        while x >= seed and x not in targets:
            x = step(x)
        result[seed] = x in targets or result[x]
    return {x for x, member in enumerate(result) if member}


def calibration():
    h = 20
    small = Ancestors((1 << h)-1, 183).close(ascents(h))
    require(small == direct_ancestors(h), "H=2 forward and inverse censuses differ")
    require(len(small) == 15 and sorted(x//3 for x in small if x % 18 == 3) == [153253],
            "H=2 calibration")
    H, J = 2, 3
    D = 2**(h-2)-1
    U = D//3**J
    visits = {}
    for i in (1, 2):
        degree = h-2+i
        for a in range(degree+1):
            value = (3**a << (degree-a))-1
            visits.setdefault(value, []).append((i,a))
    low_starts, projections = set(), 0
    for start in small:
        states = [start]
        odd_clocks = []
        while states[-1] != 1:
            s = len(states)-1
            x = states[-1]
            for i,a in visits.get(x, []):
                P = len(odd_clocks)
                if P <= a+H:
                    low_starts.add(start)
                    continue
                k = P-a-J
                cut = odd_clocks[k]
                end = s-a
                t = end-cut
                evens = a-sum(y % 2 for y in states[end:s])
                L = t+i
                gamma = states[cut]-(U << L)
                require(cut < end and 0 < gamma and gamma % 2 == 1, "canonical projection")
                require(gamma*3**J < 1 << L, "projected size")
                d, odds, _ = profile(gamma, t)
                scale = (1 << i)*3**evens
                require(odds == J+evens and scale-(1 << evens) <= d < scale
                        and states[end] == scale*D+d, "projected word")
                projections += 1
            if x % 2:
                odd_clocks.append(s)
            states.append(step(x))
            require(s < 10000, "calibration trajectory did not finish")
    require(low_starts == automatic(h) and projections > 0, "low-odd classification")
    return {"ancestors":len(small), "automatic":len(low_starts), "projected_contacts":projections}


def control():
    h = 56
    M, b = (1 << h)-1, (1 << (h-3))-1
    q = M//3
    graph = Ancestors(M, 886)
    small = graph.close(ascents(h))
    require(small == automatic(h) and all(x % 3 for x in small), "incorrect five starts")
    crest = 3**h-1
    for distance in range(1, 26):
        crest = step(crest)
        require(graph.close([crest]) == small, f"extra ancestor at clock {h+distance}")
    meeting = step(crest)
    require(profile(M, 82)[:2] == (meeting,63), "upper replay")
    require(profile(3*b, 79)[:2] == (meeting,62), "tripled replay")
    require(meeting == 17055292031628452165216, "first contact")
    low, low_odds, _ = profile(b, 280)
    require(128*low < q and b % 6 == 1 and b < q, "license")
    require(first_hit(b) == (543,309), "direct lower replay")
    early_totals = len(graph.expanded), graph.rows, graph.trials
    contact_graph = Ancestors(M, 886)
    all_at_contact = contact_graph.close([meeting])
    licenses = []
    for source in sorted(x for x in all_at_contact if x % 18 == 3):
        cofactor = source//3
        clock = count = 0
        x = source
        while x != meeting:
            require(x > 2 and clock < 10000, "visitor clock")
            count += x % 2
            x = step(x)
            clock += 1
        licenses.append([cofactor, clock, count, *first_hit(cofactor)])
    require(len(all_at_contact) == 210 and len(licenses) == 7, "first contact census")
    return {
        "auto_starts": sorted(small), "first_descent_cap": graph.cap, "first_proper_clock": 82,
        "common_state": meeting, "target_odds": 63, "visitor_clock": 79, "visitor_odds": 62,
        "b": b, "q": q, "lower_at_280": low, "lower_odds_at_280": low_odds, "first_hit_b": [543,309],
        "large_unit_targets_examined": early_totals[0], "count_clock_pairs": early_totals[1],
        "candidate_last_small_replays": early_totals[2], "small_sources_at_meeting":len(all_at_contact),
        "first_contact_cofactors_with_clocks":[
            dict(zip(("b","visitor_clock","visitor_odds","lower_first_clock","lower_first_odds"), row))
            for row in licenses]
    }


def normalized_low(m, gap, bits):
    # The original exponent h has order 3^H. Only its residue is needed.
    mask = (1 << bits)-1
    index = (1+m*pow(3, 610809, mask+1)-gap) & mask
    return (pow(9, index, 1 << (bits+3))-1)//8


def all_binary_classes(mask_file=None):
    """Classify every 23-bit multiplier for the two specified post-crest arms."""
    def table(length):
        result = []
        for x in range(1 << length):
            y,p,_ = profile(x,length)
            result.append((y,p,3**p))
        return result

    first, second = table(11), table(12)
    def run(n):
        y,odd,scale = first[n & 2047]
        y += scale*(n >> 11)
        value,tail,scale = second[y & 4095]
        return value+scale*(y >> 12), odd+tail

    period = 1 << 23
    advance = pow(3, -610809, period)
    lower, multiplier = 0, advance  # j=0 corresponds to m=3^(-H).
    mask = bytearray(period//8)
    for _ in range(period):
        hi,high_odds = run(81*lower+10)
        lo,low_odds = run(lower)
        if hi == lo and low_odds == high_odds+4:
            mask[multiplier >> 3] |= 1 << (multiplier & 7)
        lower = (9*lower+1) & (period-1)
        multiplier = (multiplier+advance) & (period-1)
    require(lower == 0 and multiplier == advance, "binary period")
    count = sum(b.bit_count() for b in mask)
    require(count == 141341 and mask[1343145 >> 3] & (1 << (1343145 & 7))
            and not mask[0] & 2, "binary classes")
    require((9**26-1)//8 > 12*3**23, "actual sources could have unequal slopes")
    first_hits = [0]*24
    powers = [3**k for k in range(24)]
    def tree(t, lo, hi, low_odds, high_odds):
        # Split by the next bit of the lower input. Once the affine forms
        # coincide every extension succeeds, which checks the flat scan.
        if lo == hi and low_odds == high_odds+4:
            first_hits[t] += 1
            return
        if t == 23 or abs(low_odds-high_odds-4) > 23-t:
            return
        for bit in (0,1):
            x = lo+bit*powers[low_odds]
            y = hi+bit*81*powers[high_odds]
            tree(t+1, step(x), step(y), low_odds+(x % 2), high_odds+(y % 2))
    tree(0, 0, 10, 0, 0)
    require(sum(n*(1 << (23-t)) for t,n in enumerate(first_hits)) == count, "binary tree count")
    quick = []
    for m in range(1 << 11):
        u = normalized_low(m,2,11)
        high, p, _ = profile(81*u+10,11)
        low, o, _ = profile(u,11)
        if high == low and o == p+4:
            quick.append(m)
    require(quick == [885,1452], "eleven-step classes")
    if mask_file:
        mask_file.write_bytes(mask)
    return {"binary_classes_at_23":count, "binary_period":period, "bitmask_sha256":sha256(mask).hexdigest(),
            "first_balanced_cylinders_by_clock":first_hits, "eleven_step_classes_mod_2048":quick}


def multipliers():
    H, N = 610809, 223910979
    J = H+1
    period = 1 << 23
    residue = pow(3, 3-H, period)
    require(residue == 1343145, "binary progression")
    target, source = (9**28-1)//8, (9**26-1)//8
    high, low = profile(target, 23), profile(source, 23)
    require(high[0] == low[0] and (high[1],low[1]) == (7,11), "base normalized meeting")
    require(target == 81*source+10 and 81*3**high[1] == 3**low[1], "affine slopes")
    require(128*(1 << J) < 4*3**(J-1), "uniform lower license")
    # Check three actual members, including the first, to 64 output bits.
    for n in (residue, residue+period, residue+128*period):
        arms = [profile(normalized_low(n,d,87),23) for d in (0,2)]
        require(arms[0][2] == high[2] and arms[1][2] == low[2] and
                (arms[0][0]-arms[1][0]) % 2**64 == 0, "actual progression replay")
    point = [profile(normalized_low(1,d,87),23) for d in (0,2)]
    pointwise = [[arm[0] % 2**64, arm[1]] for arm in point]
    require(pointwise[0][0] != pointwise[1][0], "benchmark unexpectedly meets")
    power = 3**J
    L0 = (N*power).bit_length()
    lo = (1 << L0)//power
    require((L0,lo) == (968139,278853958), "height scale")
    cycle_level = 2*J-122+1
    require(cycle_level-L0 > 1024, "early cycle boundary")
    # All odd cores <=N individually have one possible level >=cycle_level.
    # Since S_(cycle_level)>2^1024*N, their total unweighted contribution
    # sum 1/S_L^2 over those core-level pairs is less than 2^-1024.
    constant = Fraction(107,20)**2
    mass = constant*(Fraction(1,lo)-Fraction(2*N,3*(lo+1)**2)+Fraction(1,1 << 1024))
    require(mass*N < 11, "strengthened open-cover constant")
    require((lo+1)*2**45 < 4*3**45, "clock 45 must exit the proposed box")
    require(3**27*50**50 < 91**50 and 141**2 < 8*50**2, "fractional moment")
    return {
        "H":H, "J":J, "N":N, "first_level":L0, "floor_first_scale":lo, "first_small_core_level":cycle_level,
        "strong_cover_numerator_over_N":11, "binary_residue":residue, "binary_period":period,
        "normalized_words":[high[2],low[2]], "normalized_counts":[high[1],low[1]],
        "m1_at_23_mod_2_to_64_and_counts":pointwise, "three_actual_members_replayed":True
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--records", type=Path, help="optional original t1.txt.gz from Oliveira e Silva")
    parser.add_argument("--binary-mask", type=Path, help="optionally save one bit per multiplier residue")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.records:
        print("First-descent records", record_table(args.records), flush=True)
    result = {"calibration":calibration(), "control":control(), "multipliers":multipliers(),
              "all_binary_classes":all_binary_classes(args.binary_mask)}
    data = json.dumps(result, indent=2)+"\n"
    print(data, end="")
    if args.out:
        args.out.write_bytes(data.encode())

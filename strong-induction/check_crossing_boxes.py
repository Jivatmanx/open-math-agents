"""First-crossing screens and exact bounded graph certificates for shortcut Collatz."""
from argparse import ArgumentParser
from collections import deque
from functools import cache


def T(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


@cache
def block_table(bits=12):
    out = []
    for x in range(1<<bits):
        odds = 0
        for _ in range(bits):
            odds += x&1
            x = T(x)
        out.append((3**odds,x,odds))
    return out


def prefix(x, steps):
    table = block_table()
    odds = 0
    blocks,tail = divmod(steps,12)
    for _ in range(blocks):
        m,b,p = table[x&4095]
        x = m*(x>>12)+b
        odds += p
    for _ in range(tail):
        odds += x&1
        x = T(x)
    return x,odds


def pow9_binary(exponent, bits):
    """Square modulo a power of two using a mask, including at very large clocks."""
    mask = (1<<bits)-1
    value = 1
    for bit in bin(exponent)[2:]:
        value = (value*value) & mask
        if bit == "1":
            value = (9*value) & mask
    return value


def earlier_match(h, phase, width):
    """Test the actual H cylinder against width earlier normalized paths."""
    K = 3**h+1
    B = 1<<phase
    high = (pow9_binary(K & (B-1),phase+3)-1)//8
    end,odds = prefix(high,phase)
    high_slope = 3**odds
    inv = pow(B%9,-1,9)
    low = high
    stride = 1
    for gap in range(1,min(width,K-1)+1):
        # 9*low+1 is the preceding representative up to a multiple of B.
        k = ((1-low)*inv)%9
        low = (low+k*B-1)//9
        assert 0<=low<B
        stride *= 9
        low_end,low_odds = prefix(low,phase)
        if low_odds != odds+2*gap:
            continue
        difference = stride*low+(stride-1)//8-high
        assert difference & (B-1) == 0
        multiple = difference >> phase
        if low_end == end+multiple*high_slope:
            return gap
    return None


def bank_match(h, phase, width):
    """Merge equal (state, adjusted count) prefixes within a bank of earlier arms."""
    K = 3**h+1
    width = min(K-1,width)
    mask = (1<<phase)-1
    x = (pow9_binary((K-width)&mask,phase+3)-1)//8
    arms = []
    for i in range(width+1):
        arms.append((x,2*i,i))
        x = 9*x+1
    t=0
    while t<phase:
        block = min(240,phase-t)
        t += block
        retained = {}
        for x,grade,i in arms:
            x,p = prefix(x,block)
            key = x,grade+p
            if key in retained:
                earlier = retained[key]
                if i == width or earlier == width:
                    return width-min(earlier,i),t
            else:
                retained[key]=i
        arms = [(x,g,i) for (x,g),i in retained.items()]
    return None


def bounded_path(start, max_clock=None):
    x = start
    t = p = 0
    while max_clock is None or t<=max_clock:
        yield t,x,p
        if x == 1:
            return
        p += x&1
        x = T(x)
        t += 1


def true_crossing(H):
    """Under the earlier-catalogue prior, halt at a hit, cutoff or first crossing."""
    from check_normalized_scores import EarlierPaths, native, score
    K = 3**H+1
    q = (4**K-1)//3
    engine = EarlierPaths()
    earlier = native(1)
    star = -1
    for j in range(1,K):
        star = max(star,score(j,engine.first(earlier)))
        earlier = 9*earlier+1
    L = (earlier-1).bit_length()
    deadline = L+7*max(0,star+L-4*K)
    for c,y,p in bounded_path(earlier,deadline):
        if y == 1 or 128*y < q:
            return H,K,q,star,c,y,"cutoff or 1"
        if 4*K+2*p-c-star >= y.bit_length():
            return H,K,q,star,c,y,"crossing"
    raise ArithmeticError("normalized score deadline violated")


def neighbors(x, q, B):
    p = T(x)
    if p <= B:
        yield p
    if 2*x <= B:
        yield 2*x
    if x%3 == 2:
        p = (2*x-1)//3
        if p>=1:
            yield p
    if x < q and x%6 == 1 and 3*x <= B:
        yield 3*x


def valid_edge(x, y, q, B):
    return (1<=min(x,y) and max(x,y)<=B
            and (T(x)==y or T(y)==x or (x<q and x%6==1 and y==3*x)))


def bounded_decision(q, B, y):
    """Return a path, or the entire forward-closed source side of a cut."""
    if not (1<=y<=B and q>=1):
        raise ValueError("invalid target or cap")
    queue = deque([1])
    predecessor = {1:0}
    while queue:
        x = queue.popleft()
        if x == y:
            path = []
            while x:
                path.append(x)
                x = predecessor[x]
            return True,path[::-1]
        for z in neighbors(x,q,B):
            if z not in predecessor:
                predecessor[z] = x
                queue.append(z)
    return False,set(predecessor)


def check_witness(q, B, y, yes, witness):
    if yes:
        return (witness[0]==1 and witness[-1]==y and all(1<=x<=B for x in witness)
                and all(valid_edge(x,z,q,B) for x,z in zip(witness,witness[1:])))
    S = witness
    if 1 not in S or y in S or any(x<1 or x>B for x in S):
        return False
    # Verify the whole cut from the defining edges, independently of the BFS.
    for x in range(1,B+1):
        if T(x)<=B and ((x in S) != (T(x) in S)):
            return False
        if x<q and x%6==1 and 3*x<=B and x in S and 3*x not in S:
            return False
    return True


def capped_components(q, B, targets):
    """Decision by the finite graph of ordinary components. Ambient storage
    can be avoided when the queried orbits do not visit most of [1,B]."""
    labels = {}

    def label(x):
        path = []
        positions = {}
        while x not in labels and x not in positions:
            positions[x] = len(path)
            path.append(x)
            z = T(x)
            if z > B:
                terminal = x
                break
            x = z
        else:
            terminal = labels[x] if x in labels else min(path[positions[x]:])
        for node in path:
            labels[node] = terminal
        return terminal

    if B<1 or any(not 1<=x<=B for x in targets):
        raise ValueError("target outside the box")
    arcs = {}
    for b in range(1,min(q-1,B//3)+1,6):
        arcs.setdefault(label(b),set()).add(label(3*b))
    seen = {label(1)}
    todo = list(seen)
    while todo:
        for dest in arcs.get(todo.pop(),()):
            if dest not in seen:
                seen.add(dest)
                todo.append(dest)
    return [label(y) in seen for y in targets]


def screen(high):
    pending = set(range(4,high+1))
    for phase,width in ((128,4),(512,8),(2048,10),(8192,12),(32768,16),
                        (65536,32),(131072,48),(262144,56)):
        ok = {h for h in pending if earlier_match(h,phase,width) is not None}
        pending -= ok
        print(f"phase {phase}, up to {width} earlier paths: {len(ok)} newly excluded; "
              f"{len(pending)} unresolved",flush=True)
        if not pending:
            break
    print("Unresolved H:",sorted(pending),flush=True)


def check_negative_control():
    q, y = 85, 3932159
    B = 1024*y
    triples = [list(bounded_path(3*b,77)) for b in range(1,q,6)]
    assert len(triples)==14 and all(path[-1][1]==1 for path in triples)
    assert max(x for path in triples for _,x,_ in path)==4616
    assert max(path[-1][0] for path in triples)==77
    target = list(bounded_path(y,187))
    assert len(target)==188 and target[-1][1]==1
    assert target[18][1]==5811307334>B and y%3==2 and 3*2**20<y<2**22
    assert capped_components(q,B,[y])==[False]
    print(f"Convergent control y={y}, q={q}, cap={B}, first hit 187; capped ordinary basin of 1 is a cut.")


def audit_graph():
    checked = 0
    for B in (1,2,15,60,257):
        for q in (1,2,8,26,85):
            exact = capped_components(q,B,list(range(1,B+1)))
            for y in range(1,B+1):
                ans,wit = bounded_decision(q,B,y)
                assert ans==exact[y-1] and check_witness(q,B,y,ans,wit)
                checked += 1
    print(f"Independent route/cut and component decisions agree for {checked} bounded targets.")
    check_negative_control()
    for H in range(9):
        h,k,q,star,c,y,result = true_crossing(H)
        print(f"H={h}, K={k}, S*={star}, first event {result} at {c}, state bits {y.bit_length()}",flush=True)
        if result=="crossing":
            yes,path = bounded_decision(q,1024*y,y)
            assert check_witness(q,1024*y,y,yes,path)
            print("Bounded membership:",yes,"witness:",path,flush=True)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--screen",type=int)
    parser.add_argument("--bank",nargs=3,type=int,metavar=("H","CLOCK","WIDTH"),
                        help="test a bank of earlier paths up to a given clock")
    parser.add_argument("--audit",action="store_true")
    parser.add_argument("--H",type=int)
    args=parser.parse_args()
    if args.audit:
        audit_graph()
    elif args.screen is not None and args.screen>=4:
        screen(args.screen)
    elif args.bank is not None and args.bank[0]>=0 and min(args.bank[1:])>0:
        match=bank_match(*args.bank)
        print("Earlier gap and verified equal clock:" if match else "No balanced contact in this bank.",match or "")
    elif args.H is not None and args.H>=0:
        h,k,q,star,c,y,outcome = true_crossing(args.H)
        print("H,K,S*,c,Y,outcome:",h,k,star,c,hex(y),outcome)
        if outcome=="crossing":
            yes,witness=bounded_decision(q,1024*y,y)
            assert check_witness(q,1024*y,y,yes,witness)
            print("path" if yes else "source side of cut",witness if yes else sorted(witness))
    else:
        parser.error("choose --audit, --screen Hmax, --bank H CLOCK WIDTH, or --H H")

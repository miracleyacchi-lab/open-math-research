"""Exact regressions for the source-order/exceptional-edge event theorem.
Local admissible source closures need not satisfy the full UPN balance.
No finite enumeration is used to prove the universal theorem.
"""
from collections import Counter
from fractions import Fraction as Q
from math import prod


def factor(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        out[n] = out.get(n, 0)+1
    return out


def closure(beta, n):
    roots = [p for p,k in factor(beta**n+1).items() if p not in (2,5)]
    if any(k != 1 for p,k in factor(beta**n+1).items() if p not in (2,5)):
        return None
    todo = roots[:]
    children = {}
    while todo:
        p = todo.pop()
        if p in children:
            return None
        fs = factor(p+1)
        if any(k != 1 for q,k in fs.items() if q not in (2,5)):
            return None
        children[p] = [q for q in fs if q not in (2,5)]
        todo += children[p]
    return roots, children


def oddpart(n):
    while n % 2 == 0:
        n //= 2
    return n


def tau(n):
    return prod(k+1 for k in factor(n).values())


def U(B):
    return B * 2**B


def abundance(P):
    return prod((Q(p+1,p) for p in P), start=Q(1))


def partition(beta, n, forest, counts):
    roots, children = forest
    parent = {q:p for p,qs in children.items() for q in qs}
    exceptional = {p for p,qs in children.items() if qs and not (len(qs)==1 and p+1==2*qs[0])}
    J = sum(1+len(children[p]) for p in exceptional)
    starts = [p for p,qs in children.items() if not qs or p in exceptional]
    paths = []
    seen = set()
    for s in starts:
        path = [s]
        while path[-1] in parent and parent[path[-1]] not in exceptional:
            path.append(parent[path[-1]])
        assert not seen.intersection(path)
        seen.update(path)
        assert path[-1] == 1+2**(len(path)-1)*(s-1)
        assert len(path)-1 < s-1
        assert path[-1] < U(s)
        assert abundance(path) <= Q(s+1,s-1)
        simple = s not in exceptional and path[-1] in roots
        if simple:
            r = path[-1]
            d = next(k for k in range(1,n+1) if pow(beta,k,r)==r-1)
            assert n % d == 0 and (n//d) % 2 == 1
            assert (r-1) % (2*d) == 0 and r <= beta**d+1
            event = d
            counts['simple_order_checks'] += 1
        else:
            event = s
            counts['special_path_checks'] += 1
        paths.append((simple,event,path))
        counts['path_checks'] += 1
    assert seen == set(children)
    assert sum(not s for s,_,_ in paths) <= J
    assert len({d for s,d,_ in paths if s}) <= tau(oddpart(n))
    counts['partition_checks'] += 1
    return J, paths


def cut_checks(paths, counts):
    P = [p for _,_,ps in paths for p in ps]
    assert len(P) == len(set(P))
    total = abundance(P)
    for B in range(3,10):
        kept = [p for _,ev,ps in paths if ev <= B for p in ps]
        assert all(p <= 5**B+1 for p in kept)
        for m in range(2,8):
            M = 2**m
            if any(B < ev <= U(M) for _,ev,_ in paths):
                continue
            omitted = [ps for _,ev,ps in paths if ev>B]
            assert all(ps[0]>M for ps in omitted)
            s = sum((Q(2,ps[0]+1) for ps in omitted),Q(0))
            assert total - abundance(kept) <= total*s
            counts['event_gap_controls'] += 1


def main():
    counts = Counter()
    for beta,nmax in ((2,24),(5,12)):
        for n in range(1,nmax+1):
            counts['source_inputs'] += 1
            C = closure(beta,n)
            if C is None:
                continue
            counts['local_admissible_sources'] += 1
            _,paths = partition(beta,n,C,counts)
            cut_checks(paths,counts)
    for a,e in ((2,1),(6,1),(18,4)):
        A,B = closure(2,a),closure(5,e)
        assert A is not None and B is not None
        assert not set(A[1]).intersection(B[1])
        P = list(A[1])+list(B[1])
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        _,u = partition(2,a,A,counts)
        _,v = partition(5,e,B,counts)
        cut_checks(u+v,counts)
        Te = Q(2*5**e,5**e+1)
        assert abundance(P)<Te
        # Test uniform rational gap for every subset of these small exact supports.
        for mask in range(1<<len(P)):
            kept=[p for i,p in enumerate(P) if mask>>i&1]
            D=prod(kept)
            assert Te-abundance(kept)>=Q(1,5*D*D)
            counts['exact_rational_gap_controls']+=1
        counts['known_E_outside_H2']+=1
    for m in range(1,65):
        M=2**m
        # Exact geometric tail in the full (2,5)-smooth grid.
        s=Q(0)
        for w in range(m+1):
            h=1
            while 2**h*5**w<=M:
                h+=1
            s+=Q(4,2**h*5**w)
        s+=Q(1,2*5**m)
        assert s<=Q(4*m+5,M)
        counts['smooth_tail_controls']+=1
    for V in range(1,25):
        for J in range(0,21):
            S=V*V+J+1
            m=64*S
            assert 8*m+12+4*J <=528*S
            assert m-2*V*V-3>=59*S
            assert 528*S<2**(59*S)
            counts['constant_controls']+=1
    for k,v in sorted(counts.items()):
        print(f'{k}={v}')
    print('PASS')

if __name__=='__main__':
    main()

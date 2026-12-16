from math import gcd, prod
from random import Random
from sympy import factorint


def v(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def row_divisibility():
    cases = 0
    for b in (2, 5):
        for T in range(1, 41):
            for h in range(1, T + 1):
                k, r = divmod(T, h)
                for d0 in range(1, 9):
                    for d1 in range(1, 9):
                        M = b**h*d0-d1
                        if M <= 0 or (b**T+d1) % M:
                            continue
                        B = max(d0, d1)
                        A = d1**k*b**r+d0**k*d1
                        assert A % M == 0
                        s = A//M
                        assert b**r*(s*d0*b**(h-r)-d1**k) == d1*(s+d0**k)
                        if b**h >= 2*B:
                            assert s <= 2*B**k
                            assert b**r <= 3*B**(k+1)
                            assert b**(h-r) <= 4*B**(k+1)
                            assert b**h <= 12*B**(2*(k+1))
                        if b == 5 and d1 == 1:
                            assert 2*d0**(k-1) >= b**h
                        cases += 1
    return cases


def source_controls():
    cases = even_classified = splits = 0
    for b in (2, 5):
        for E in range(2, 37):
            F = b**E+1
            ff = factorint(F)
            for p, multiplicity in ff.items():
                p = int(p)
                if p in (2, 5) or multiplicity != 1:
                    continue
                h = v(p+1, b)
                M = F//p
                assert (M+1) % b**h == 0
                D = (M+1)//b**h
                assert D > 0 and h <= E
                if b == 2:
                    assert h <= (2 if E % 2 else 1)
                else:
                    assert D % 4 == 3
                    if h:
                        k, r = divmod(E, h)
                        assert (D**k+b**r) % M == 0
                        assert 2*D**(k-1) >= b**h
                for g in range(1, E):
                    if E % g == 0 and E//g % 2 and E//g >= 3:
                        assert M >= b**g+1
                        splits += 1
                if b == 2 and E % 2 == 0 and all(s == 5 or m == 1 for s,m in ff.items()):
                    B = D
                    K = (2*B).bit_length()-1
                    if E > max(K*K,2*B,10):
                        G = E & -E
                        u = E//G
                        if u == 1:
                            assert M == 1 and D == 1 and F == p
                        else:
                            assert len(factorint(u)) == 1 and sum(factorint(u).values()) == 1
                            assert G <= K and F//(2**G+1) == p and D == 2**(G-1)+1
                        even_classified += 1
                cases += 1
    return cases, splits, even_classified


def forest(rows, b, q, K, L):
    H = W = 0
    front = set()
    states = [(H,W,1,q**K-b**L,front.copy())]
    birth = {}
    root_pairs = cut_pairs = 0
    for p,h,w,children in rows:
        cs = set(children)
        assert cs <= front and p == b**h*q**w*prod(cs)-1
        assert p not in birth and gcd(p,b*q) == 1
        before = states[-1]
        U = prod(front-cs)
        H += h
        W += w
        front = (front-cs)|{p}
        R = prod(front)
        z = q**(K-W)*R-b**(L+H)
        assert z > 0 and before[3] > 0
        assert b**h*before[3]-z == q**(K-W)*U
        assert p*before[3] > b**(L+before[0])
        birth[p] = len(states)
        states.append((H,W,R,z,front.copy()))
    for j,(Hj,Wj,Rj,zj,Fj) in enumerate(states):
        for i,(Hi,Wi,Ri,zi,Fi) in enumerate(states[:j]):
            G = gcd(Ri,Rj)
            gap = b**(Hj-Hi)*zi-zj
            assert gap > 0 and gap % (q**(K-Wj)*G) == 0
            cut_pairs += 1
        for p in Fj:
            i = birth[p]
            for r in Fj:
                l = birth[r]
                if i < l:
                    h = states[l][0]-states[l-1][0]
                    assert b**h*states[i-1][3]*states[l-1][3] > q**(K-states[l][1])*b**(L+states[i-1][0])
                    root_pairs += 1
    return states, cut_pairs, root_pairs


def synthetic(rng,b,q):
    front = set()
    rows = []
    last = 0
    for _ in range(rng.randrange(2,10)):
        cs = tuple(rng.sample(sorted(front),rng.randrange(len(front)+1)))
        J = prod(cs)
        h = rng.randrange(0,7)
        w = rng.randrange(0,7)
        # Use positive h,w in fallback so label is coprime to both bases.
        p = b**h*q**w*J-1
        if p <= last or p%2 == 0 or gcd(p,b*q)!=1:
            h=w=1
            while b**h*q**w*J-1<=last:
                h+=1
            p=b**h*q**w*J-1
        front=(front-set(cs))|{p}
        rows.append((p,h,w,cs))
        last=p
    return rows


if __name__ == '__main__':
    print('divisibility controls',row_divisibility())
    print('source controls / divisor splits / large-even classified',source_controls())
    rng=Random(105220261216)
    cuts=pairs=0
    for b,q in ((2,5),(5,2)):
        for _ in range(500):
            rows=synthetic(rng,b,q)
            L=rng.randrange(0,10)
            K=sum(r[2] for r in rows)+(L+sum(r[1] for r in rows))*3+2
            _,c,p=forest(rows,b,q,K,L)
            cuts+=c;pairs+=p
    binary=[(3,2,0,()),(7,3,0,()),(11,2,0,(3,)),(13,1,0,(7,)),(19,2,1,()),(37,1,0,(19,)),(109,1,1,(11,))]
    five=[(79,1,4,()),(157,0,1,(79,)),(313,0,1,(157,))]
    for rows,b,q,K,L,D in [(binary,2,5,3,6,1203),(five,5,2,7,3,3)]:
        states,c,p=forest(rows,b,q,K,L)
        assert states[-1][3]==1 and states[-2][3]==D
        print('known source',b,'penultimate',D)
    ordinary=[p for p,*_ in binary+five]
    assert (2**18+1)*(5**4+1)*prod(p+1 for p in ordinary)==2**19*5**4*prod(ordinary)
    print('synthetic forests=1000 cut pairs',cuts,'live-root pairs',pairs)
    print('PASS exact arithmetic controls; synthetic forests are not UPNs')

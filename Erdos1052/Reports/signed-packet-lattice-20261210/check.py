#!/usr/bin/env python3
"""Finite exact arithmetic regressions, not a proof by sampling."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
from random import Random


def ceil_div(x, y):
    return -(-x // y)


def unit_up(n, b):
    while gcd(n, b) != 1:
        n += 1
    return n


def valuation(n, b):
    h = 0
    while n % b == 0:
        h += 1
        n //= b
    return h


def signed(s, km, kp, qm, qp, c):
    z = 2 ** (km + kp)
    d = qm * qp - z
    ap = 2**s + 2**((s+1)//2) + 1
    am = 2**s - 2**((s+1)//2) + 1
    if not (qm > 1 and qm % 2 == qp % 2 == 1 and 0 < d < z and d*ap > z):
        return
    rm, rp = F(qm, 2**km), F(qp, 2**kp)
    if rm < F(am, 2**s) or rp < F(ap, 2**s):
        return
    assert 4*d*d > z
    assert d != 1
    c['signed_profiles'] += 1
    g = F(d, z)
    if g <= F(1, 4):
        L = (s-1)//2
        ep = F(1, 2**L)
        r, t = rm-1+ep, rp-1-ep
        assert km >= 1 and kp >= 1
        assert g+ep*ep == (1+ep)*r+(1-ep)*t+r*t
        assert r >= F(1, 2**km)
        assert ep*ep < F(41, 16)*g
        if kp >= L:
            assert t >= F(1, 2**kp)
            c['signed_large_kplus'] += 1
        else:
            assert t >= ep and t >= F(1, 2**(kp+1))
            assert ep*ep < g/2
            c['signed_small_kplus'] += 1
        c['signed_negative' if rm < 1 else 'signed_positive'] += 1


def base_packet(b, m, N, km, kp, qm, qp, c):
    z = b**(km+kp)
    d = qm*qp-z
    ap = b**m+1
    am = (b**N+1)//ap
    if not (qm > 1 and gcd(qm*qp,b)==1 and 0 < d < z and d*ap > z):
        return
    rm, rp = F(qm,b**km), F(qp,b**kp)
    if rm < F(am,b**(N-m)) or rp <= F(ap,b**m):
        return
    assert 4*d*d > z
    c['base_profiles'] += 1
    if F(d,z) <= F(1,4):
        ep = F(1,b**m)
        g = F(d,z)
        r,t = rm-1+ep,rp-1-ep
        assert km >= 1 and kp >= 1
        assert ep < F(3,2)*g
        assert r >= F(1,b**km) and t >= F(1,2*b**kp)
        assert g+ep*ep == (1+ep)*r+(1-ep)*t+r*t
        c['base_small_gap'] += 1


def synthetic(c):
    rng = Random(1052)
    for s in range(5, 42, 2):
        L=(s-1)//2
        am=2**s-2**(L+1)+1
        ap=2**s+2**(L+1)+1
        for km in range(1,s+1):
            for kp in range(1,s+1):
                z=2**(km+kp)
                qm0=unit_up(max(3,ceil_div(am*2**km,2**s)),2)
                for qm in [qm0,qm0+2,qm0+2*rng.randrange(0,16)]:
                    qp0=unit_up(max(1,ceil_div(ap*2**kp,2**s), z*(ap+1)//(ap*qm)+1),2)
                    for qp in [qp0,qp0+2,qp0+2*rng.randrange(0,16)]:
                        signed(s,km,kp,qm,qp,c)
    for b in (2,3,5,7):
        for m in range(1,13):
            ap=b**m+1
            for t0 in (3,5,7):
                N=m*t0; am=(b**N+1)//ap
                for km in range(1,min(N-m,24)+1):
                    for kp in range(1,m+1):
                        z=b**(km+kp)
                        qm0=unit_up(max(2,ceil_div(am*b**km,b**(N-m))),b)
                        for qm in (qm0,unit_up(qm0+2,b)):
                            qp0=unit_up(max(1,ap*b**kp//b**m+1,z*(ap+1)//(ap*qm)+1),b)
                            for qp in (qp0,unit_up(qp0+1,b)):
                                base_packet(b,m,N,km,kp,qm,qp,c)
    for m in range(1,101):
        ap=2**m+1
        for k in range(1,6*m+1):
            d0=(-pow(2,k,ap))%ap
            for d in (d0,d0+ap,d0+2*ap):
                if d>0 and d%2 and d<2**(m-1):
                    assert d==1 and k%(2*m)==m
                    c['low_core_residues']+=1
                c['core_residue_profiles']+=1


def pure_minus(c):
    for h in range(3,1001):
        s=2*h-1
        assert 2**(h-1)*(2**h-2)+1==2**s-2**h+1
        if any(h%p==0 for p in range(2,isqrt(h)+1)):
            continue
        if h in (3,5,7):
            assert (4*(2**h-2)+1)%({3:5,5:11,7:5}[h])==0
        elif (h-1)%10:
            assert any((2**j*(2**h-2)+1)%11==0 for j in range(10))
        else:
            x=2**((h-1)//5)
            q=x*x-x+1
            P=2**(2*h-2)-2**(h-1)+1
            assert 1<q<P and P%q==0
        c['pure_minus_prime_height_controls']+=1


def actual(c):
    known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
    for fs in known:
        assert prod(p**e+1 for p,e in fs.items())==2*prod(p**e for p,e in fs.items())
        P={p for p,e in fs.items() if p!=2 and e==1}
        parent={p:next(q for q,e in fs.items() if (q**e+1)%p==0) for p in P}
        assert all(sum((q**e+1)%p==0 for q,e in fs.items())==1 for p in P)
        def path(p):
            L=[]
            while p in P:
                L.append(p);p=parent[p]
            return L,p
        D=sorted(p for p in P if path(p)[1]==2)
        a=fs[2]
        if a%4!=2:continue
        b=2**valuation(a,2)
        for mask in range(1<<len(D)):
            T={p for i,p in enumerate(D) if mask>>i&1};V=set(D)-T
            if any(set(path(p)[0])&T for p in V):continue
            k=a-sum(valuation(p+1,2) for p in V)
            Q=F(2**a+1,2**(a-k))*prod(F(p+1,p) for p in V)
            assert Q.denominator==1
            d=Q-2**k
            if not V:continue
            if a>=10:
                assert 4*d*d>2**k and d!=1
                c['actual_signed_prefixes']+=1
            if a>b:
                U=2**b+1;Vplus={p for p in V if U%path(p)[0][-1]==0}
                Vminus=V-Vplus
                qminus=F((2**a+1)//U,2**sum(valuation(p+1,2) for p in Vminus))*prod(F(p+1,p) for p in Vminus)
                if Vplus and qminus>1:
                    assert 4*d*d>2**k
                    c['actual_incomplete_core_prefixes']+=1
                if not Vplus and d<2**(b-1):
                    assert d==1 and k%(2*b)==b
                    c['actual_complete_core_low_defect']+=1


def main():
    c=Counter();pure_minus(c);synthetic(c);actual(c)
    for n in range(15):
        for mask in range(1<<n):
            w=[bool(mask>>i&1) for i in range(n)]
            G=sum(w);J=sum(not any(w[i:i+3]) for i in range(n-2))
            assert n<=J+3*G+2
            c['bad_word_profiles']+=1
    print(dict(sorted(c.items())))

if __name__=='__main__':main()

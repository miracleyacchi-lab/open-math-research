#!/usr/bin/env python3
"""Exhaustive bounded-E check using the proved determinant identity."""
from math import gcd, isqrt
from collections import Counter, defaultdict
import argparse

def spf_table(n):
    f=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if f[i]==i:
            for j in range(i*i,n+1,i):
                if f[j]==j:f[j]=i
    return f

def divisors(n,f):
    ds=[1]
    while n>1:
        a=f[n];e=0
        while n%a==0:e+=1;n//=a
        ds=[d*a**b for d in ds for b in range(e+1)]
    return ds

def sparse_rows(kmax):
    rows=defaultdict(list);p=5
    while 2*(p-1)*(p-2)-1<=kmax:
        a,b=p-1,(p-1)*(p-2);i=3
        while (k:=2*b-1)<=kmax:
            rows[k].append((p,i))
            a,b=b,(p-2)*b-a+1;i+=1
        p+=1
    return rows

def scan(B):
    f=spf_table(2*B*B+1);rows=sparse_rows(2*B*B);s=Counter()
    for E in range(1,B+1,2):
        for W in divisors(E,f):
            D=E//W
            for J in range(1,(2*E-1)//3+1,2):
                F=E*E+J*W
                if gcd(E,J)!=1 or F%4:continue
                s['determinant_parameters']+=1
                for a in divisors(F,f):
                    if a>=E or a%2 or (a+E)%J:continue
                    b=F//a
                    if b<=a or (b+E)%J:continue
                    u,v=(a+E)//J,(b+E)//J
                    if u<3 or u%2==0 or v%2==0 or gcd(u,v)!=1:continue
                    s['quotient_candidates']+=1
                    assert J*u*v==E*(u+v)+W
                    k,l=D*u,D*v
                    x,y=v*(l+1),u*(k+1);h=gcd(x,y);P,Q=x//h,y//h
                    if P*2>k+3:continue
                    P3,Q3=gcd(P,l),gcd(Q,k)
                    if P3*Q3!=W:continue
                    H=gcd((k+1)//2,(l+1)//2)
                    assert J==4*H*H*(P//P3)*(Q//Q3)-D*D*W
                    C=Q*v*v-P*u*u
                    assert C%W==0 and (C//W)*J==P-Q
                    assert (v-u)%(2*H)==0
                    s['balanced_ratios']+=1
                    for p,i in [((k+3)//2,2)]+rows.get(k,[]):
                        if p<5 or p%P:continue
                        q=(p//P)*Q
                        if not 4<=q<p:continue
                        assert p*k*(k+1)==q*l*(l+1)
                        s['first_crystal_candidates']+=1
                        t,target=1,(l+1)//2;last=0;j=1
                        while t<target:
                            last,t=t,(q-2)*t-last+1;j+=1
                        if t==target:raise AssertionError(('COLLISION',E,W,J,p,q,i,j))
        s['E_values']+=1
    return s

def matrix_diagnostic():
    from random import Random
    rng=Random(17122026)
    for _ in range(10000):
        primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];rng.shuffle(primes)
        m=[[primes[3*a+b]**rng.randrange(4) for b in range(3)] for a in range(3)]
        Qa=[primes[9+a]**rng.randrange(3)*m[a][rng.randrange(3)]**rng.randrange(2) for a in range(3)]
        Pb=[primes[12+b]**rng.randrange(3) for b in range(3)]
        for b in range(3):
            a=rng.randrange(3)
            if gcd(Qa[a],m[a][b])==1:Pb[b]*=m[a][b]**rng.randrange(2)
        P=Pb[0]*Pb[1]*Pb[2];Q=Qa[0]*Qa[1]*Qa[2]
        A=[Qa[a]*m[a][0]*m[a][1]*m[a][2] for a in range(3)]
        B=[Pb[b]*m[0][b]*m[1][b]*m[2][b] for b in range(3)]
        assert gcd(P,Q)==1
        assert all(gcd(A[a],B[b])==m[a][b] for a in range(3) for b in range(3))
        assert all(gcd(Q,A[a])==Qa[a] for a in range(3))
        assert all(gcd(P,B[b])==Pb[b] for b in range(3))
    return 10000

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-E',type=int,default=1001);args=ap.parse_args()
    assert args.max_E>=1
    s=scan(args.max_E)
    print('max_E='+str(args.max_E))
    for k in ('E_values','determinant_parameters','quotient_candidates','balanced_ratios','first_crystal_candidates'):print(k+'='+str(s[k]))
    print('matrix_diagnostics='+str(matrix_diagnostic()))
    print('collisions=0\nPASS')

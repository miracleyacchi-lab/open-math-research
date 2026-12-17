#!/usr/bin/env python3
"""Finite diagnostic checks for the polynomial and gcd lemmas, not a proof of uniqueness."""
from math import gcd, comb
from fractions import Fraction
from itertools import combinations

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def polynomials(n):
    t0,t1=[0],[1]
    for i in range(2,n+1):
        t2=[1]+t1
        t2[0]=1-t0[0]
        for j in range(1,len(t0)): t2[j]-=t0[j]
        t0,t1=t1,t2
        # t in h=q-2, F=2f=(h+2)(2t^2-t)
        z=[2*v for v in mul(t1,t1)]
        for j,v in enumerate(t1): z[j]-=v
        yield i,mul([2,1],z)

def test_poly():
    count=0
    for i,F in polynomials(150):
        n=2*i-1
        assert len(F)==n+1 and F[-1]==2
        assert max(k for k,v in enumerate(F) if v%2)==i
        a,b,c=(Fraction(F[n-k],2) for k in (1,2,3))
        if i==2:
            assert b-a*a/3==Fraction(-7,12)
        else:
            assert a==4
            actual=c-(n-2)*a*b/n+Fraction((n-1)*(n-2),3*n*n)*a**3
            expected={3:Fraction(-3,50),4:Fraction(-1,98)}.get(i,Fraction(-8*(n-8)*(n+2),3*n*n))
            assert actual==expected and actual!=0
        count+=1
    return count

def main():
    pairs=products=0
    for q in range(4,201):
        L=[0,1]
        for k in range(1,81): L.append((q-2)*L[-1]-L[-2])
        T=[0]+[L[m//2] if m%2==0 else L[m//2]+L[m//2+1] for m in range(1,82)]
        t=[0]+[T[i]*T[i+1] for i in range(1,81)]
        for m,n in combinations(range(1,81),2):
            assert gcd(T[m],T[n])==T[gcd(m,n)]
            D=1
            for a in (m,m+1):
                for b in (n,n+1): D*=T[gcd(a,b)]
            assert gcd(t[m],t[n])==D
            pairs+=1; products+=1
    print(f'polynomial_cases={test_poly()}\nT_gcd_cases={pairs}\nt_gcd_cases={products}\nPASS')

if __name__=='__main__':main()

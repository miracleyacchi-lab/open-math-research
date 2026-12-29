#!/usr/bin/env python3
"""Exact arithmetic replay for AOP sufficient-sector witness families.
These checks do not prove the geometric theorems; see the proof notes.
No astronomical full tensor product M is constructed.
"""
def prime(p):
    return p>=2 and all(p%k for k in range(2,int(p**0.5)+1))
for p in (x for x in range(5,60) if prime(x)):
    D=2**p+1
    L=D-2
    # Binary mixed room-one family.
    E=2**p-3
    r=pow(2,E,D)
    q=r-1
    m=L-q-1
    assert r==(D+1)//2 and 2*q-L==1 and 6<=m+2 and E>=4*(p+1)
    # Binary mixed lower q=L-1 family.
    E=2**p-p-1
    assert pow(2,E,D)==L and E>=4*(p+1)
    if p>=7:
        # Binary mixed upper q=3 family; all-axis no-split.
        a,b=2**p-6*p+2,2*p-1
        assert a>=4 and a+3*b==L
        E=a+2*b
        assert pow(2,E,D)==4 and E>=4*(p+1)
        t_mod4=((pow(2,E,4*D)-4)%(4*D))//D
        assert t_mod4==0 and L-6<D-4 and (L-7)>3
    # No-binary dims 3/9 family.
    Dc=(3**(2*p)+1)//2
    Lc=Dc-3
    K=Lc//2
    assert K%(4*p)==1
    b=2*p-1
    a=K-4*b
    assert a>0 and 2*a+8*b==Lc
    E=a+2*b
    assert E>=8*p and pow(3,E,Dc)==27
    tc_mod3=((pow(3,E,3*Dc)-27)%(3*Dc))//Dc
    assert tc_mod3==0 and Lc>=80 and 32<=Lc and Lc-78<Dc-9
    # maximum condition for arbitrary chosen-axis c=3, q=26
    c,q=3,26
    assert Lc>=max(k*(q+c-k)+k-1 for k in range(2,c+1))
print('Exact witness-family residue/size/same-sign obstruction checks PASS for primes 5..59')
assert 2**17>=19**4
for B in range(1,33):
    n=max(17,3*B+3)
    assert n>=3*B+1
    assert 2**n>=(n+2)**4
print('Bounded-factor sufficient integer thresholds PASS for B=1..32')

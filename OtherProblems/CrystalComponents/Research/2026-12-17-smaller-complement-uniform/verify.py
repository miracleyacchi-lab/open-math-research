#!/usr/bin/env python3
"""Exact bounded-complement scan for smaller cofactor k; no arbitrary index/parameter cutoff."""
from math import gcd,isqrt
from collections import Counter
from time import monotonic
import argparse

def t(p,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(p-2)*b-a+1
    return b

def K(p,i):return 2*t(p,i)-1

def Nval(p,i):
    k=K(p,i);return p*k*(k+1)

def icbrt(n):
    a=1<<((n.bit_length()+2)//3)
    while True:
        b=(2*a+n//(a*a))//3
        if b>=a:break
        a=b
    while (a+1)**3<=n:a+=1
    while a**3>n:a-=1
    return a

def check_l(p,q,i,k,l,stats):
    assert l>k and l%2 and p*k*(k+1)==q*l*(l+1)
    stats['balanced']+=1
    a,b=0,1;j=1
    while 2*b-1<l:a,b=b,(q-2)*b-a+1;j+=1
    assert 2*b-1!=l,('COLLISION',p,q,i,j,k,l)

def disjoint(M):
    S=Counter();C=108*M**12; qmax=max(5,isqrt(C-1))
    for q in range(4,qmax+1):
        a,b=t(q,2),t(q,3);j=3
        while True:
            l=2*b-1;N=q*l*(l+1)
            if N>=C*q**3:break
            S['cubic_rows']+=1;p=icbrt(N//4)+1
            assert p<=q or Nval(p,2)!=N,('COLLISION',p,q,2,j)
            a,b=b,(q-2)*b-a+1;j+=1
    print('I cubic',dict(qmax=qmax,**S),flush=True)
    for p in range(5,(9*M*M+7)//4+1):
        a,b=t(p,2),t(p,3);i=3
        while 4*(k:=2*b-1)<9*M*M*p:
            N=p*k*(k+1);S['sparse_rows']+=1
            for q in range(4,p):
                if Nval(q,i+1)>N:break
                if 16*k*k>=81*M**4*p*q:continue
                S['q_candidates']+=1
                if N%q:continue
                S['divisible']+=1
                l=(isqrt(1+4*(N//q))-1)//2
                if l>k and l%2 and l*(l+1)==N//q:check_l(p,q,i,k,l,S)
            a,b=b,(p-2)*b-a+1;i+=1
    print('I',dict(S),flush=True);return S

def pp(h):
    if h<3 or h%2==0:return False
    for d in range(3,isqrt(h)+1,2):
        if h%d==0:
            while h%d==0:h//=d
            return h==1
    return True

def reduced(M):
    # For u<=M or u=h*m', h prime power, h<=j+1, m'<=M, (h,m')=1.
    h0=5
    while h0*(h0-3)**(2*(h0-2))<75*(M*h0)**15:h0+=1
    us=set(range(3,M+1,2));us.update(h*m for h in range(3,h0,2) if pp(h) for m in range(1,M+1,2) if gcd(h,m)==1)
    U=max(us,default=1);S=Counter();spf=list(range(2*U*U+3))
    for i in range(2,isqrt(len(spf)-1)+1):
        if spf[i]==i:
            for z in range(i*i,len(spf),i):
                if spf[z]==z:spf[z]=i
    print('II bounds',dict(h_first_fail=h0,u_max=U,u_values=len(us)),flush=True)
    def divisors(a,b):
        f=Counter({2:2})
        for x in (a,b):
            while x>1:s=spf[x];f[s]+=1;x//=s
        ds=[1]
        for s,e in f.items():ds=[d*s**k for d in ds for k in range(e+1)]
        return ds
    def check(u,v,D,p,C,i,k):
        if v<=u or v%2==0 or gcd(u,v)!=1:return
        num=p*u*u+C
        if num%(v*v):return
        q=num//(v*v)
        if 4<=q<p:check_l(p,q,i,k,D*v,S)
    for u in sorted(us):
        for C in range(1,(5*u*u-1)//7+1):
            A=u*u-2*C;W=4*C*(u*u+C)
            for B in divisors(C,u*u+C):
                S['cubic_divisors']+=1
                if (B-3*u)%A or (u**3-W//B)%A:continue
                D=(B-3*u)//A;v=(u**3-W//B)//A
                if D<=0 or D%2==0:continue
                k=D*u;p=(k+3)//2
                if p>=5:check(u,v,D,p,C,2,k)
        for p in range(5,u*u+2):
            a,b=t(p,2),t(p,3);i=3
            while (k:=2*b-1)<p*u*u:
                S['sparse_rows']+=1
                if k%u==0:
                    D=k//u
                    for C in range(1,(p*u*u-1)//k+1):
                        S['sparse_C_candidates']+=1
                        den=p*u-C*D;num=p*u*u+C
                        assert den>0
                        if num%den==0:check(u,num//den,D,p,C,i,k)
                a,b=b,(p-2)*b-a+1;i+=1
    print('II',dict(S),flush=True);return S

def common_small(M):
    j=3;S=Counter()
    while 4**(j-1)<25*M**3*(j+1)**3:
        C=(M*(j+1))**3;q=5
        while (q-3)**(2*(j-1))<C*q*q:
            N=Nval(q,j);S['second_rows']+=1
            if N<C*q**3:
                for i in range(2,j):
                    lo=q+1;hi=(M*(j+1)*q+3)//2
                    while lo<=hi:
                        p=(lo+hi)//2;V=Nval(p,i);S['binary_checks']+=1
                        assert V!=N,('COLLISION',p,q,i,j)
                        if V<N:lo=p+1
                        else:hi=p-1
            q+=1
        j+=1
    print('III',dict(j_first_fail=j,**S),flush=True);return S

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-complement',type=int,default=9);M=ap.parse_args().max_complement;assert M>=1
    st=monotonic();a=disjoint(M);b=reduced(M);c=common_small(M)
    print('RESULT',dict(M=M,case_I=dict(a),case_II=dict(b),case_III=dict(c),collisions=0,seconds=round(monotonic()-st,3)),flush=True)

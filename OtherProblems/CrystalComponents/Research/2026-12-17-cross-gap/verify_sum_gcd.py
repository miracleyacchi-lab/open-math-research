"""Exhaust all crystal collisions with gcd of the two sums <= a given bound."""
from math import gcd,isqrt
from array import array
import argparse

def spf_table(n):
    spf=array('I',range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for m in range(p*p,n+1,p):
                if spf[m]==m:
                    spf[m]=p
    return spf

def factor_into(n,f,spf):
    while n>1:
        p=spf[n]; n//=p
        f[p]=f.get(p,0)+1

def bounded_even_divisors(f,cap):
    a=[1]
    for p,e in f.items():
        if p>cap:
            continue
        prev=a[:]; power=1
        for _ in range(e):
            power*=p
            if power>cap: break
            a.extend(d*power for d in prev if d*power<=cap)
    return (d for d in a if d%2==0)

def scan(C):
    stats=dict(first_rows=0,sum_divisors=0,quotient_candidates=0,balanced_pairs=0,hits=0)
    if C<2:
        return stats
    spf=spf_table(2*C*C)
    for p in range(5,(C*C-1)//4+1):
        tprev,t=0,1
        while True:
            tprev,t=t,(p-2)*t-tprev+1
            k=2*t-1
            if k>=2*C*C: break
            stats['first_rows']+=1
            S=p*(k+1); N=k*S; n=N-1
            f={};factor_into(p,f,spf);factor_into(k+1,f,spf)
            for G in bounded_even_divisors(f,C):
                if G*G<=4*p or k>=2*G*G: continue
                stats['sum_divisors']+=1
                v=S//G
                max_D=isqrt((G*G-1)//(4*p))
                for D in range(1,max_D+1,2):
                    if k%D: continue
                    u=k//D
                    if not (1<=u<v and gcd(u,v)==1):continue
                    stats['quotient_candidates']+=1
                    num=G*u; den=D*v+1
                    if num%den: continue
                    q=num//den
                    if not 4<=q<p:continue
                    stats['balanced_pairs']+=1
                    U=G*u
                    delta=U*U-4*n
                    if delta<0:continue
                    z=isqrt(delta)
                    if z*z!=delta or (U-z)%2:continue
                    a,b=(U-z)//2,(U+z)//2
                    if a<=1 or a*b!=n:continue
                    assert U*U==q*(a+1)*(b+1)
                    stats['hits']+=1
                    print('COLLISION',dict(p=p,q=q,k=k,G=G,D=D,n=n,a=a,b=b))
    print('RESULT',dict(max_sum_gcd=C,**stats),flush=True)
    return stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-gcd',type=int,default=1000);args=ap.parse_args();scan(args.max_gcd)

"""Exact exhaustive superset search for collision with l = m*s^a, m <= M.
No arbitrary parameter/index cutoff: inequalities derived in PROOF.md.
"""
from math import isqrt
import argparse,time

def eta(i): return i if i%2 else i+1

def tval(p,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(p-2)*b-a+1
    return b

def K(p,i): return 2*tval(p,i)-1

def Nval(p,i):
    k=K(p,i);return p*k*(k+1)

def icbrt(n):
    if n==0:return 0
    # floating estimate only; exact integer corrections enforce floor.
    # Use integer Newton for large values beyond convenient float range.
    if n.bit_length()<100:
        a=int(n**(1/3))
    else:
        a=1<<((n.bit_length()+2)//3)
        while True:
            b=(2*a+n//(a*a))//3
            if b>=a:break
            a=b
    while (a+1)**3<=n:a+=1
    while a**3>n:a-=1
    return a

def complement(l):
    a=l;maxpower=1;d=3
    while d*d<=a:
        if a%d==0:
            pp=1
            while a%d==0:a//=d;pp*=d
            maxpower=max(maxpower,pp)
        d+=2
    maxpower=max(maxpower,a)
    return l//maxpower

def scan(M):
    C=3*M; limit=C**3
    counts=dict(cubic_second_rows=0,cubic_balanced=0,cubic_hits=0,sparse_first_rows=0,sparse_q_candidates=0,sparse_divisible=0,sparse_balanced=0,sparse_hits=0)
    hits=[]
    # For i=2: l < (3M)^3 q, q < (3M)^3 because q>=6 implies K_3(q)>=q^2;
    # q=4,5 are included automatically for M>=1.
    for q in range(4,limit):
        j=3;a,b=tval(q,2),tval(q,3)
        while (l:=2*b-1)<limit*q:
            N=q*l*(l+1)
            p=icbrt(N//4)+1
            counts['cubic_second_rows']+=1
            if p>q and p*(2*p-3)*(2*p-2)==N:
                counts['cubic_balanced']+=1
                m=complement(l)
                if m<=M: hits.append((p,2,q,j,m,N-1));counts['cubic_hits']+=1
            a,b=b,(q-2)*b-a+1;j+=1
    print('cubic',counts,flush=True)
    i=3
    while 2**(i-1)<5*M*M*(i+1)**2:
        B=M*M*eta(i)**2
        # p < B+2 from K_i(p)>p(p-2).
        for p in range(5,B+2):
            if (p-3)**(i-1)>=p*B:break
            k=K(p,i)
            if k>=p*B:continue
            N=p*k*(k+1);counts['sparse_first_rows']+=1
            for q in range(4,p):
                if Nval(q,i+1)>N:break
                counts['sparse_q_candidates']+=1
                if N%q:continue
                counts['sparse_divisible']+=1
                R=1+4*(N//q);z=isqrt(R)
                if z*z!=R:continue
                l=(z-1)//2
                if l<=k or l%2==0 or l*(l+1)!=N//q:continue
                counts['sparse_balanced']+=1
                m=complement(l)
                if m>M:continue
                j=i+1;a,b=tval(q,i),tval(q,j)
                while 2*b-1<l:a,b=b,(q-2)*b-a+1;j+=1
                if 2*b-1==l:hits.append((p,i,q,j,m,N-1));counts['sparse_hits']+=1
        i+=1
    print(dict(M=M,first_failed_index=i,**counts,hits=hits),flush=True)
    return hits

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-complement',type=int,default=20);a=ap.parse_args();assert a.max_complement>=1
    st=time.monotonic();assert not scan(a.max_complement);print('PASS seconds',round(time.monotonic()-st,3))

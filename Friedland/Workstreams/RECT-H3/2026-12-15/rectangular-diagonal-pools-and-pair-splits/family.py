import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g39'),str(base/'../multi-donor-chunks-and-full-windows')]
from explore import fmt,negative
from math import ceil

def star(A,B,C):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not (A%2==0 and A>=6 and B>=5 and L<C<(A-1)*(B-1) and m>=B and 0<q<s):return
    M=m+1;lo=m;K=2*B-m;k=K-1;j=s-q
    if K<3 or k*(C-M)>2*(R-M):return
    D=M-B;benefit=M*min(D,K-2)
    if benefit<=0:return
    delta=max(0,K*(C-lo)-2*(R-lo));H=(delta+benefit-1)//benefit
    if j*H>q:return
    return R,m,q,j,H,delta,benefit

def family(k,p,s):
    assert k>=3 and 1<=p<=k-2 and (s-1)%k==0
    T=k*(p+1);j=(T-1)//2;rho=T-2*j;B=k+p+1;M=k+2*p+2;R=s*M-j
    C=B+2*M*((s-1)//k)
    return 2*s,B,C,R,j,rho

def prove_check(k,p,s):
    A,B,C,R,j,rho=family(k,p,s);L=A+B-2;E=A*B-R;M=k+2*p+2
    assert 4<=B<A<C<(A-1)*(B-1) and L<C
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    v=star(A,B,C);assert v and v[:4]==(R,M-1,s-j,j)
    assert v[5]==C-2*p-3-rho
    t=(k-1)//2
    assert t*(L-t+1)<=E<(t+1)*(L-t) and E>t*L
    assert B<2*(k+1)
    return v

if __name__=='__main__':
    from random import Random
    rng=Random(43);n=0
    for k in list(range(3,80))+[101,1000,10001,10**6]:
        for p in sorted({1,k-2,*[rng.randrange(1,k-1) for _ in range(min(k,8))]}):
            for _ in range(50):
                s=2*(k*(p+1))**2+rng.randrange(0,10**6)
                s+=(1-s)%k
                prove_check(k,p,s);n+=1
    print('general k,p family exact arithmetic',n,'PASS',flush=True)
    out=[]
    for k in range(3,14):
        for p in range(1,k-1):
            for s in range(1+k,max(2,3*k**3),k):
                A,B,C,R,j,rho=family(k,p,s)
                v=star(A,B,C)
                if v and v[0]==R and v[1]==B+p and A>=B and negative(A,B,C)[0]:
                    out.append((A*B*C,A,B,C,k,p,s,v));break
    print('small instances',sorted(out)[:20],flush=True)

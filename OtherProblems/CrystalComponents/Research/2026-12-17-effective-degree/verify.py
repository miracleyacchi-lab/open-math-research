from fractions import Fraction as F
from math import gcd,lcm,ceil
from functools import lru_cache
from argparse import ArgumentParser

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def add(a,b,sign=1):
    c=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]+=v
    for i,v in enumerate(b):c[i]+=sign*v
    return trim(c)

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(b): c[i+j]+=v*w
    return trim(c)

def power(a,n):
    b=[F(1)]
    while n:
        if n&1:b=mul(a,b)
        n//=2
        if n:a=mul(a,a)
    return b

def ev(a,x):
    z=0
    for v in reversed(a):z=z*x+v
    return z

@lru_cache(None)
def fpoly(i):
    t0,t1=[F(0)],[F(1)]
    for _ in range(1,i):
        t0,t1=t1,add(add([0]+t1,t0,-1),[1])
    return mul([2,1],add(mul(t1,t1),[v/2 for v in t1],-1))

@lru_cache(None)
def approximation(i,d):
    N=2*i-1
    assert d>=3 and N%d==0
    m=N//d
    f=fpoly(i)
    A=[F(0)]*m+[F(1)]
    for k in range(1,m+1):
        A[m-k]=(f[N-k]-power(A,d)[N-k])/d
    R=add(f,power(A,d),-1)
    assert len(R)-1==N-m-1,(i,d,R)
    alpha=F(4,d)
    c=F(1)
    for k in range(1,m):c*= (alpha+k-1)/k
    lead=c*(alpha-1)*(2*m+alpha)/(m*(m+1))
    if (d,m)==(3,1):lead=F(-7,36)
    if (d,m) in ((3,3),(5,1)):lead-=F(1,2*d)
    assert R[-1]==d*lead,(i,d,R[-1],d*lead)
    Hf=sum(map(abs,f[:-1]));HA=sum(map(abs,A[:-1]));HR=sum(map(abs,R[:-1]));SR=HR+abs(R[-1]);
    T=ceil(max(2,2*Hf,2*HA))
    a=abs(R[-1])/ (d*2**d);b=SR*2**(d-1)/d
    den=lcm(*(v.denominator for v in A))
    # Exact denominators at primes dividing d, all sample integer inputs.
    D=d**m
    for k in range(1,m+1):
        v=k
        while (g:=gcd(v,d))>1:
            D*=g;v//=g
    if i==2:D*=2
    assert den==D,(i,d,den,D)
    for x in (0,1,2,3,4,17,100):
        assert ev(A,x).denominator==D,(i,d,x,D)
    return A,R,T,a,b,den

def ceilroot(a,n):
    assert a>=0 and n>0
    hi=1<<((a.bit_length()+n-1)//n)
    lo=0
    while lo<hi:
        m=(lo+hi)//2
        if m**n>=a:hi=m
        else:lo=m+1
    return lo

def bound(i,j,d):
    assert i<j
    A,R,T,a,b,D=approximation(i,d)
    B,S,U,c,e,E=approximation(j,d)
    assert D!=E
    return max(T,U,ceil(lcm(D,E)*(b+e))), (T,U,ceil(lcm(D,E)*(b+e)))

def value(i,q):
    a,b=0,1
    for _ in range(1,i):a,b=b,(q-2)*b-a+1
    return 2*q*b*(2*b-1)-1

def find(i,n,q):
    lo,hi=q+1,max(q+1,ceilroot(n,2*i-1)+4)
    while value(i,hi)<n:hi*=2
    while lo<hi:
        m=(lo+hi)//2
        if value(i,m)<n:lo=m+1
        else:hi=m
    return lo if value(i,lo)==n else None

def modvalue(i,q,M):
    a,b=0,1
    for _ in range(1,i):a,b=b,((q-2)*b-a+1)%M
    return (2*q*b*(2*b-1)-1)%M

def sieve_candidates(i,j,Q):
    """Every true integer solution survives: reduce p modulo each M."""
    good=bytearray(b'\x01')*(Q+1)
    good[:4]=b'\x00'*min(4,Q+1)
    primes=[p for p in range(3,252) if all(p%k for k in range(2,int(p**.5)+1))]
    mods=[8,16,32,64,9,27,81,25,125,49]+primes
    for M in mods:
        image={modvalue(i,p,M) for p in range(M)}
        for r in range(min(M,Q+1)):
            if modvalue(j,r,M) not in image:
                good[r::M]=b'\x00'*((Q-r)//M+1)
    q=good.find(b'\x01',4)
    while q!=-1:
        yield q
        q=good.find(b'\x01',q+1)

def main():
    ap=ArgumentParser()
    ap.add_argument('--scan',action='store_true')
    ap.add_argument('--max-q',type=int,default=20000000)
    ap.add_argument('--pair',type=int,nargs=2)
    args=ap.parse_args()
    count=0
    for i in range(2,42):
        N=2*i-1
        for d in range(3,N+1,2):
            if N%d==0:approximation(i,d);count+=1
    print('root_coefficient_cases=',count,flush=True)
    pairs=[args.pair] if args.pair else [(2,5),(2,8),(3,8),(5,8),(4,11),(2,11)]
    for i,j in pairs:
        d=gcd(2*i-1,2*j-1)
        if not (2<=i<j and d>1):raise ValueError('require 2<=i<j and gcd(2i-1,2j-1)>1')
        B,parts=bound(i,j,d)
        print(i,j,d,'q_max',B+2,'x_bound_components',parts,flush=True)
        if args.scan and B+2<=args.max_q:
            hits=[]; survivors=0
            for q in sieve_candidates(i,j,B+2):
                survivors+=1
                p=find(i,value(j,q),q)
                if p:hits.append((p,q))
            print('exhaustive',i,j,'covered_q',B-1,'survivors',survivors,'hits',hits,flush=True)
        elif args.scan:
            print('SCAN_SKIPPED: q_max exceeds --max-q',flush=True)
if __name__=='__main__':main()

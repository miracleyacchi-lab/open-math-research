"""Exact integer audit of the two/triple collision donor allocation gates.
No floating point or tensor rank extrapolation."""
from functools import lru_cache
from itertools import product

def ceil(x,y):return -(-x//y)
def cap(t,H,m):return min(t//2,(m-1)*t-H)
def F(n,S,l,u):
    if n==0:
        assert S==0;return 0
    assert n*l<=S<=n*u
    return (S-max(S%2,n*(l+l%2)-S,S-n*(u-u%2),0))//2

def pmax(D,T,tau,m,H):
    p0=cap(tau,H,m);gap=tau//2-p0
    if not gap:return F(D,T,tau,m)
    j=min(D,T-D*tau)
    return (D-j)*p0+F(j,T-(D-j)*tau,tau+1,m)

def pclosed(D,T,tau,m,H):
    p0=cap(tau,H,m);gap=tau//2-p0
    lo=tau+(gap>0)
    vals=[T//2,T-D*ceil(lo,2),D*(m//2)]
    if gap:vals.append(D*p0+(T-D*tau)*((tau+1)//2-p0))
    return min(vals)

def demand(G,V,B,h):
    q,b=divmod(B,h)
    return max(0,G*B-h*V,b*(G*(q+1)-V))

def interval(a,m,G):
    r=ceil(a*m*m,a+2*m-2); H=m*m-r; h=m-1; D=(a-3*G)//2
    lo=max(1,ceil(m*(m+2)-3*r,2*m));hi=m//6
    tau=max(4,ceil(H+2,h));B=ceil(3*H,2)-h*m
    if D<1 or lo>hi or tau>m:return None
    L=max(G*lo,r-G*m-D*m); U=min(G*hi,r-G*m-D*tau)
    if L>U:return None
    return D,r,H,h,lo,hi,tau,B,L,U

def exact_interval(a,m,G):
    z=interval(a,m,G)
    if z is None:return None
    D,r,H,h,lo,hi,tau,B,L,U=z
    q,b=divmod(B,h);S=r-G*m
    # W=max(w0+w1*V); P=min(P0+P1*V) (double all expressions to avoid halves)
    ws=[(0,0),(2*G*B,-2*h),(2*b*G*(q+1),-2*b)]
    p0=cap(tau,H,m);gap=tau//2-p0;l=tau+(gap>0)
    ps=[(S,-1),(2*S-2*D*ceil(l,2),-2),(2*D*(m//2),0)]
    if gap:
        c=(tau+1)//2-p0
        ps.append((2*D*p0+2*c*(S-D*tau),-2*c))
    for w0,w1 in ws:
        for p0,p1 in ps:
            k=w1-p1;j=p0-w0
            if k>0:U=min(U,j//k)
            elif k<0:L=max(L,ceil(-j,-k))
            elif j<0:return None
    return (L,U) if L<=U else None

def old(a,m):
    for G in range(a%2 or 2,(a-2)//3+1,2):
        z=exact_interval(a,m,G)
        if z:return G,z[0]
    return None

def choices(t,m,H,maxQ):
    C=(m-1)*t-H
    for q in range(min(t//3,C//3,maxQ)+1):
        p=min((t-3*q)//2,C-3*q)
        if (q==0 and p>=2) or (q>0 and t>=6 and p+3*q>=6):yield p,q

@lru_cache(None)
def donor_dp(D,T,tau,m,H,maxQ):
    # Pareto nondominated (total forest edges, total clusters, triple count)
    if D==0:return {(0,0,0):()} if T==0 else {}
    out={}
    for t in range(max(tau,T-(D-1)*m),min(m,T-(D-1)*tau)+1):
        for p,q in choices(t,m,H,maxQ):
            for (E,C,Q),rec in donor_dp(D-1,T-t,tau,m,H,maxQ-q).items():
                key=E+p+2*q,C+p+q,Q+q
                out[key]=((t,p,q),)+rec
    # Pareto for fixed Q
    keep={}
    for Q in {k[2] for k in out}:
        high=-1
        for E,C,_ in sorted((k for k in out if k[2]==Q),reverse=True):
            if C>high:keep[E,C,Q]=out[E,C,Q];high=C
    return keep

def extended(a,m):
    r=ceil(a*m*m,a+2*m-2); H=m*m-r; h=m-1; sigma=2*h*r-a*H
    for G in range(a%2 or 2,(a-2)//3+1,2):
        z=interval(a,m,G)
        if z is None:continue
        D,r,H,h,lo,hi,tau,B,L,U=z
        for V in range(L,U+1):
            k,j=divmod(V,G);vs=[k]*(G-j)+[k+1]*j
            ws=[max(0,B-h*v) for v in vs];W=sum(ws)
            T=r-G*m-V
            # Upper bound: forest edges <= t/2 + Q/2 and <= available capacity-Q
            Qmax=min(T//3,(sigma-sum(max(0,-(3*H-2*h*(m+v))) for v in vs)-sum((3*H-2*h*(m+v))%2 for v in vs if 3*H-2*h*(m+v)>0))//2)
            if Qmax<1 or 2*W>T+Qmax:continue
            # current upper bound for receiver color degree
            if max(ws)>T//2:continue
            # avoid massive DP; bounded search only
            if D>18 or T-D*tau>30:continue
            for (E,C,Q),rec in donor_dp(D,T,tau,m,H,Qmax).items():
                if E>=W and C>=max(ws):return G,vs,ws,rec
            donor_dp.cache_clear()
    return None

if __name__=='__main__':
    n=0
    for m in range(6,35):
        for H in range(0,m*m-m+1):
            tau=max(4,ceil(H+2,m-1))
            if tau>m:continue
            for D in range(1,5):
                for T in range(D*tau,D*m+1):
                    assert pclosed(D,T,tau,m,H)==pmax(D,T,tau,m,H),(m,H,D,T,tau)
                    n+=1
    print('closed donor comparisons',n,flush=True)
    n=0
    for a in range(5,102):
        for m in range(ceil(a,3)*3,ceil(7*a,4)+4,3):
            for G in range(a%2 or 2,(a-2)//3+1,2):
                z=interval(a,m,G)
                if z is None:continue
                D,r,H,h,lo,hi,tau,B,L,U=z
                brute=[]
                for V in range(L,U+1):
                    q,s=divmod(V,G)
                    W=(G-s)*max(0,B-h*q)+s*max(0,B-h*(q+1))
                    assert demand(G,V,B,h)==W
                    if W<=pmax(D,r-G*m-V,tau,m,H):brute.append(V)
                closed=exact_interval(a,m,G)
                assert (None if not brute else (min(brute),max(brute)))==closed
                if closed:assert len(brute)==closed[1]-closed[0]+1
                n+=1
    print('exact interval comparisons',n,flush=True)
    # Exhaustively compare min demand with literal receiver allocations on small instances.
    n=0
    for G in range(1,5):
        for h in range(2,9):
            for B in range(-2,25):
                ds={}
                for vs in product(range(1,6),repeat=G):
                    V=sum(vs);W=sum(max(0,B-h*v) for v in vs)
                    ds[V]=min(ds.get(V,W),W)
                for V,W in ds.items():assert W==demand(G,V,B,h);n+=1
    print('literal receiver allocations',n,flush=True)
    n=0; successes=[];oldn=0
    for a in range(5,100,2):
        for m in range(ceil(a,3)*3,ceil(7*a,4)+1,3):
            if old(a,m):oldn+=1;continue
            n+=1
            res=extended(a,m)
            if res:
                successes.append((a,m,res));print('extension',a,m,res,flush=True)
                if len(successes)>=8:break
        if len(successes)>=8:break
    print('bounded extension scan old success',oldn,'old failure candidates',n,'new successes',len(successes),flush=True)

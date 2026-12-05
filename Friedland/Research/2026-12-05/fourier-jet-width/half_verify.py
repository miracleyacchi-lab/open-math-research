"""Half-divisibility extension: actual Fourier cycles, paired wings and full-prefix tests."""
from verify import rank,make_cols,matrix,literal,powers_polynomial
import numpy as np
from sympy import primitive_root
from math import ceil

def basis(n,i):
    x=np.zeros(n,dtype=np.int64);x[i]=1;return x

def colors(k,l,shift):
    assert k%l==0 and l>=3
    out={};cursor=0
    for start in range(k):
        if start in out:continue
        cyc=[start];v=(start+shift)%k
        while v!=start:cyc.append(v);v=(v+shift)%k
        n=len(cyc);q,r=divmod(n,l);seq=list(range(l))*q+list(range(r))
        if r==1 and q:seq[-2],seq[-1]=seq[-1],seq[-2]
        for v,c in zip(cyc,seq):out[v]=(c+cursor)%l
        cursor=(cursor+r)%l
    assert all(out[i]!=out[(i+shift)%k] for i in range(k))
    assert all(list(out.values()).count(c)==k//l for c in range(l))
    return out

def inner(a,b,k,w,u,p,rng):
    l=2*k//w;m=k-l
    root=pow(int(primitive_root(p)),(p-1)//k,p)
    F=np.array([[pow(root,i*j,p) for i in range(k)] for j in range(k-1)],dtype=np.int64)
    G=np.array([[pow(root,-i*j,p) for i in range(k)] for j in range(k-1)],dtype=np.int64)
    assert rank(F[:,1:],p)==k-1
    for shift in range(1,k):
        if l>=3:colors(k,l,shift)
    for retry in range(12):
        W=rng.integers(0,p,size=(m,k))
        good=True
        for s in range(1,k):
            B=[powers_polynomial(w,[u[i],u[(i-s)%k]],p) for i in range(k)]
            A=np.concatenate([np.kron(W[:,i:i+1],B[i])%p for i in range(k)],axis=1)
            if rank(A,p)!=k*(w-2) or rank(A.T,p)!=k*(w-2):good=False;break
        if good:break
    else:raise AssertionError(('inner',p,k,w))
    out=[]
    for h in range(m):
        for j in range(k-1):
            x=np.zeros(a,dtype=np.int64);y=np.zeros(b,dtype=np.int64)
            x[:k]=W[h]*F[j]%p;y[:k]=G[j];out.append((x,y))
    return out,retry

def same_pair(a,b,k,w,p,j1,j2,transpose=False):
    # k marked rows and two unmarked columns, or transpose.
    l=2*k//w;groups=[];color=0;row=0
    while color<l-(3 if l%2 else 0):
        groups.append((list(range(row,row+w)),(color,color+1)))
        row+=w;color+=2
    triple=l%2==1
    if triple:
        h=w//2
        for i in range(3):groups.append((list(range(row,row+h)),(color+i,color+(i+1)%3)));row+=h
    assert row==k
    X=[]
    for I,c in groups:
        for i in I[1:]:
            for j in (j1,j2):X.append((basis(a,i)-basis(a,I[0]),basis(b,j)))
    if triple:
        reps=[I[0] for I,c in groups[-3:]]
        z=pow(int(primitive_root(p)),(p-1)//6,p)
        for lam in (z,p-1,pow(z,5,p)):
            assert pow(lam,3,p)==p-1
            x=np.zeros(a,dtype=np.int64);x[reps]=[1,-lam,lam*lam%p]
            X.append((x,basis(b,j1)+lam*basis(b,j2)))
    assert len(X)==2*k-l
    return [(y,x) for x,y in X] if transpose else X

def opposite_pair(a,b,k,w,i,j):
    # arbitrary mixtures of (i,marked column) and (marked row,j)
    l=2*k//w;col=[[] for _ in range(l)]
    for m in range(2*k):col[m%l].append(m)
    out=[]
    for c in col:
        assert len(c)==w
        for m in c[1:]:
            q=np.zeros(2*k,dtype=np.int64);q[m]=1;q[c[0]]=-1
            x=basis(a,i);y=basis(b,j);x[:k]=q[0::2];y[:k]=q[1::2];out.append((x,y))
    assert len(out)==2*k-l
    return out

def audit(a,b,k,w,p,rng):
    u=rng.choice(np.arange(1,p),size=k,replace=False)
    cols=make_cols(a,b,k,w,u,p)
    core=[]
    for i in range(k,a):
        for j in range(k,b):core.append((basis(a,i),basis(b,j)))
    ip,retry=inner(a,b,k,w,u,p,rng)
    probes=core+ip
    hc=list(range(k,a));vc=list(range(k,b));counts=[0,0,0]
    # first exercise same-orientation pairs wherever possible, then opposite
    while len(vc)>=2:
        i,j=vc[:2];vc=vc[2:];ps=same_pair(a,b,k,w,p,i,j)
        cs=[c for c in cols if c[0]<k and c[1] in (i,j)]
        A=matrix(ps,cs,w,p);assert A.shape[0]==A.shape[1] and rank(A,p)==len(cs) and rank(A.T,p)==len(cs)
        probes+=ps;counts[0]+=1
    while len(hc)>=2:
        i,j=hc[:2];hc=hc[2:];ps=same_pair(b,a,k,w,p,i,j,True)
        cs=[c for c in cols if c[1]<k and c[0] in (i,j)]
        A=matrix(ps,cs,w,p);assert A.shape[0]==A.shape[1] and rank(A,p)==len(cs) and rank(A.T,p)==len(cs)
        probes+=ps;counts[0]+=1
    if hc and vc:
        i=hc.pop();j=vc.pop();ps=opposite_pair(a,b,k,w,i,j)
        cs=[c for c in cols if (c[0]==i and c[1]<k) or (c[0]<k and c[1]==j)]
        A=matrix(ps,cs,w,p);assert A.shape[0]==A.shape[1] and rank(A,p)==len(cs) and rank(A.T,p)==len(cs)
        probes+=ps;counts[1]+=1
    if hc or vc:
        h=ceil(k*(w-1)/w)
        for retry2 in range(12):
            ps=[]
            for _ in range(h):
                if hc:
                    y=np.zeros(b,dtype=np.int64);y[:k]=rng.integers(0,p,size=k);ps.append((basis(a,hc[0]),y))
                else:
                    x=np.zeros(a,dtype=np.int64);x[:k]=rng.integers(0,p,size=k);ps.append((x,basis(b,vc[0])))
            cs=[c for c in cols if (hc and c[0]==hc[0] and c[1]<k) or (vc and c[1]==vc[0] and c[0]<k)]
            A=matrix(ps,cs,w,p)
            if rank(A,p)==len(cs) and rank(A[:-w],p)==(h-1)*w:break
        else:raise AssertionError('tail')
        retry+=retry2;probes+=ps;counts[2]+=1
    D=len(cols);assert len(probes)==ceil(D/w)
    direct=0
    if w<=6 and k<=10:
        A=matrix(probes,cols,w,p)
        assert rank(A,p)==D and rank(A.T,p)==D
        for t in sorted(set([0,len(probes)//2,max(0,len(probes)-1),len(probes)])):
            M=literal(a,b,k,w,u,probes[:t],p)
            target=w*a*b-D+min(t*w,D)
            assert rank(M,p)==target and rank(M.T,p)==target
            direct+=1
    print('half',p,'w,k,a,b',w,k,a,b,'rank',D,'probes',len(probes),'wing pairs same/opposite/tail',counts,'retries',retry,flush=True)
    return D,len(probes),direct,retry,counts

if __name__=='__main__':
    tests=total=probes=direct=retries=0;counts=np.zeros(3,dtype=int)
    for p in (2521,7561):
        rng=np.random.default_rng(210000+p)
        for w,k in ((4,6),(4,10),(6,9),(6,15),(8,12),(8,20),(10,15),(12,18)):
            for a,b in ((k,k),(k,k+2),(k+2,k+3),(k+1,k+1),(k,k+1)):
                d,n,t,r,c=audit(a,b,k,w,p,rng);tests+=1;total+=d;probes+=n;direct+=t;retries+=r;counts+=c
    print('TOTAL HALF',tests,'sum rank',total,'probes',probes,'direct prefixes',direct,'retries',retries,'wing pairs same/opposite/tail',counts.tolist(),flush=True)

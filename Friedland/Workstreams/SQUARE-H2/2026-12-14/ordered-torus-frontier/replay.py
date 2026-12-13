"""Exact bounded-frontier certificate for paired width-two head/core anchors.
Input: prior diagonal-stack/inputs.json (a,m,h,seed) or the same triples.
Uses the previous quotient checker (rref/null/marks/residual), with the new
ordered torus leading-coefficient test. Requires Python 3 and NumPy.
"""
import argparse, json
import numpy as np
P=1009

def rref(M,n):
    M=np.array(M,dtype=np.int64,copy=True)%P; p=[]; t=0
    for j in range(n):
        z=np.flatnonzero(M[t:,j])
        if not len(z):continue
        i=t+z[0]; M[[i,t]]=M[[t,i]];M[t]=M[t]*pow(int(M[t,j]),-1,P)%P
        u=M[:,j].copy();u[t]=0;M=(M-u[:,None]*M[t])%P
        p.append(j);t+=1
        if t==len(M):break
    return M,p

def null(M,n):
    R,p=rref(np.array(M).reshape(-1,n),n);f=[j for j in range(n) if j not in p];K=np.zeros((n,len(f)),dtype=np.int64)
    K[f,np.arange(len(f))]=1
    if p:K[p,:]=-R[:len(p),f]%P
    return K

def marks(a,h,k):
    t=[pow(11,i,P) for i in range(k)];s=h-1
    Y=np.array([[pow(x,u,P) for u in range(h)] for x in t],dtype=np.int64).reshape(k,h)
    Z=np.array([[pow(x,s*v,P) for v in range(h)] for x in t],dtype=np.int64).reshape(k,h)
    I=np.eye(h,dtype=np.int64); base=np.einsum('ti,tj->tij',Y,Z).reshape(k,h*h); K=[]
    for i in range(a):
        C=base if i>=k else np.vstack((base,np.kron(I,Z[i]),np.kron(Y[i],I)))
        K.append(null(C,h*h));assert K[-1].shape[1]==h*h-k-(2*h-2 if i<k else 0)
        assert not np.any(C@K[-1]%P)
    return Y,Z,K

def residual(a,h,Y,Z,W,rng):
    # Own-arm quotient: private long factors normalized to (1,s,y),(1,t,z).
    k=len(Y);N=W.shape[-1];p=2*h+1
    X=rng.integers(0,P,(a,a));A,piv=rref(np.c_[X,np.eye(a,dtype=np.int64)],a)
    if len(piv)!=a:return None
    inv=A[:,a:];assert np.array_equal(X@inv%P,np.eye(a,dtype=np.int64))
    y=rng.integers(0,P,(a,h+1));z=rng.integers(0,P,(a,h+1))
    E=a*max(0,p-(a-1));f=E//a;D=E+N
    Fs=(X@W.reshape(a,-1)%P).reshape(a,h,h,N); lifts=[];rows=[]
    for i in range(a):
        dy=(y-y[i])%P;dz=(z-z[i])%P
        core=((dy[:,1:,None]*dz[:,None,1:]).reshape(a,h*h)%P)@Fs[i].reshape(h*h,N)%P
        M=np.c_[dy[:,0]*dz[:,0],dy[:,0,None]*dz[:,1:],dz[:,0,None]*dy[:,1:],core]%P
        M=np.delete(M,i,axis=0);R,pv=rref(M,p)
        if len(pv)!=min(p,a-1):return None
        free=[j for j in range(p) if j not in pv];assert len(free)==f
        T=np.zeros((p,D),dtype=np.int64)
        for j,c in enumerate(free):T[c,i*f+j]=1
        if pv:
            T[pv,i*f:(i+1)*f]=-R[:len(pv),free]%P;T[pv,E:]=-R[:len(pv),p:]%P
        lifts.append(T)
        for v in R[len(pv):,p:]:rows.append(np.r_[np.zeros(E,dtype=np.int64),v])
    for j in range(k):
        v=np.zeros((4,D),dtype=np.int64)
        for i in range(a):
            R=lifts[i][1:h+1];C=lifts[i][h+1:];F=Fs[i];alpha=inv[j,i]
            rr=Z[j]@R%P;cc=Y[j]@C%P
            v[0]=(v[0]+alpha*rr)%P;v[1]=(v[1]-alpha*y[i,0]*rr)%P
            v[2]=(v[2]+alpha*cc)%P;v[3]=(v[3]-alpha*z[i,0]*cc)%P
            v[1,E:]=(v[1,E:]-alpha*(np.kron(y[i,1:],Z[j])%P)@F.reshape(h*h,N))%P
            v[3,E:]=(v[3,E:]-alpha*(np.kron(Y[j],z[i,1:])%P)@F.reshape(h*h,N))%P
        rows.extend(v)
    M=np.array(rows,dtype=np.int64).reshape(-1,D);R,pv=rref(M,E)
    if len(pv)!=E:return None
    S=R[E:,E:];d=a*(a-2*h-2)+4*k
    assert len(S)==d
    return S

def frontier(S,sizes,d,N):
    # S is a list of d-row templates; each of the N columns belongs to one slice.
    ends=np.cumsum(sizes); starts=np.r_[0,ends[:-1]]; piv={}; maxwidth=0; maxlive=0
    for b,start in enumerate(range(0,N,d)):
        end=min(start+d,N); i=int(np.searchsorted(ends,start,side='right'));j=int(np.searchsorted(ends,end-1,side='right'))
        lo=int(starts[i]);hi=int(ends[j]);width=hi-lo;maxwidth=max(maxwidth,width)
        assert width<=d+2*(max(sizes)-1)
        M=S[b%len(S)][:end-start,lo:hi]
        for row in M:
            v=row.copy();
            while True:
                nz=np.flatnonzero(v)
                if not len(nz):return False,maxwidth,maxlive,b
                c=int(nz[0]);col=lo+c
                if col not in piv:
                    v=v*pow(int(v[c]),-1,P)%P;piv[col]=(lo,v.copy());break
                off,u=piv[col];l=col-off
                # Earlier pivot row ends no later than current row's interval.
                assert off+len(u)<=hi and col>=lo
                v[c:c+len(u)-l]=(v[c:c+len(u)-l]-v[c]*u[l:])%P
            maxlive=max(maxlive,len(piv))
        # Later rows cannot meet fully processed slices. Drop those pivots.
        cutoff=int(starts[j]) if end<hi else hi
        if any(c not in piv for c in range(lo,cutoff)):return False,maxwidth,maxlive,b
        piv={c:v for c,v in piv.items() if c>=cutoff}
    assert not piv
    return True,maxwidth,maxlive,b+1

def test(a,m,h,tries=2):
    q=(m-h)//2;r=(a*m*m+a+2*m-3)//(a+2*m-2);k=r-a*q;d=a*(a-2*h-2)+4*k
    Y,Z,K=marks(a,h,k);sizes=[z.shape[1] for z in K];N=sum(sizes);B=(N+d-1)//d
    assert d>0 and B<=q and m==2*q+h
    W=np.zeros((a,h,h,N),dtype=np.int64);off=0
    for i,V in enumerate(K):
        n=V.shape[1];W[i,:,:,off:off+n]=V.reshape(h,h,n);off+=n
    # The residual function only eliminates one head, not the full stack.
    L=min(B,(max(sizes)+d-1)//d+1)
    for trial in range(tries):
        rng=np.random.default_rng(2026121400+10000*a+m+trial*10000000);S=[]
        for j in range(L):
            for retry in range(8):
                s=residual(a,h,Y,Z,W,rng)
                if s is not None:break
            else:raise RuntimeError('private boundary failure')
            assert s.shape==(d,N);S.append(s)
        ok,w,live,step=frontier(S,sizes,d,N)
        if ok:break
    return dict(a=a,m=m,h=h,k=k,q=q,d=d,N=N,heads=B,templates=L,width=w,live=live,step=step,trial=trial,passed=ok)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--case',nargs=2,type=int);ap.add_argument('--tries',type=int,default=2);args=ap.parse_args()
    assert __debug__ and all(P%i for i in range(2,32))
    with open(args.inputs) as f:cases=[tuple(c[:3]) for c in json.load(f)]
    assert len(cases)==len(set(cases))==107
    if args.case:cases=[c for c in cases if c[:2]==tuple(args.case)]
    assert cases
    for c in cases:print(json.dumps(test(*c,args.tries)),flush=True)

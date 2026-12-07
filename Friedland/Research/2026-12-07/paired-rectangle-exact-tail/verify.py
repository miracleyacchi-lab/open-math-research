"""Exact GF(p) replay of rectangle-pole tail. All entries actual factor parameters."""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def rr(A,p):
    A=np.array(A,dtype=np.int64).copy()%p;n,m=A.shape;P=[]
    for j in range(m):
        i=len(P)
        if i==n: break
        v=np.flatnonzero(A[i:,j])
        if not len(v):continue
        h=i+int(v[0]);A[[i,h]]=A[[h,i]];A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        act=np.flatnonzero(A[i+1:,j])+i+1
        A[act,j:]=(A[act,j:]-A[act,j,None]*A[i,j:])%p
        P.append(j)
    return A,P

def rank(A,p): return len(rr(A,p)[1])

def inv(A,p):
    A=np.array(A,dtype=np.int64);n=len(A);R=np.column_stack([A,np.eye(n,dtype=np.int64)])%p
    for j in range(n):
        v=np.flatnonzero(R[j:,j]);assert len(v)
        h=j+int(v[0]);R[[j,h]]=R[[h,j]];R[j]=R[j]*pow(int(R[j,j]),-1,p)%p
        a=R[:,j].copy();a[j]=0;R=(R-a[:,None]*R[j])%p
    return R[:,n:]


def layout(s,m):
    S=s-1;L=S*S-1;k=m-S;E=[L-(S-1)]+[L]*(s-1);D0=sum(E)
    assert D0%2==0 and k>=D0 and 2*max(E)<=D0
    tokens=[i for i,e in enumerate(E) for _ in range(e)];half=D0//2
    pairs=list(zip(tokens[:half],tokens[half:]));assert all(i!=j for i,j in pairs)
    pi=np.full((s,k),-1,dtype=int);events=[];rects=[]
    for t,(i,j) in enumerate(pairs):
        a,b=2*t,2*t+1;rects.append((i,j,a,b))
        pi[i,a]=a;pi[i,b]=b;pi[j,a]=b;pi[j,b]=a
        events.extend([(i,a,b,j),(i,b,a,j),(j,a,b,i),(j,b,a,i)])
    for i in range(s):
        rows=np.flatnonzero(pi[i]<0);cols=np.array(sorted(set(range(k))-set(pi[i][pi[i]>=0])),dtype=int)
        assert len(rows)==len(cols)
        allowed=np.ones((len(rows),len(cols)),dtype=np.int8)
        loc={c:j for j,c in enumerate(cols)}
        for ri,t in enumerate(rows):
            for j in range(s):
                if i!=j and int(pi[j,t]) in loc: allowed[ri,loc[int(pi[j,t])]]=0
        match=maximum_bipartite_matching(csr_matrix(allowed),perm_type='column');assert np.all(match>=0),(s,m,i,len(rows))
        pi[i,rows]=cols[match]
    assert all(len(set(row))==k for row in pi)
    assert all(len(set(col))==s for col in pi.T)
    for i,t,h,j in events:assert pi[i,h]==pi[j,t]
    return pi,events,rects


def evalH(u,v,S):
    """Coordinates of a scalar evaluation on core cells except (0,0)."""
    return np.outer(u,v).reshape(-1)[1:]


def test(s,m,p,seed):
    rng=np.random.default_rng(seed);S=s-1;L=S*S-1;d=2*L;D=s*d;k=m-S
    pi,events,rects=layout(s,m);ip=np.argsort(pi,axis=1);idx={(i,t):e for e,(i,t,h,j) in enumerate(events)};N=len(events)
    assert N+2*(S-1)==D
    U=rng.integers(0,p,(s,k,S));V=rng.integers(0,p,(s,k,S))
    # distinct nonzero limiting slopes, each rectangle pair has the same slope within its group.
    T0=np.tile(2*np.arange(1,k+1,dtype=np.int64),(s,1));direction=np.zeros((s,k),dtype=np.int64)
    assert 2*k+1<p
    for i,j,t,h in rects:
        for g in (i,j):T0[g,h]=T0[g,t];direction[g,h]=1
    T=T0+direction
    assert all(len(set(row))==k for row in T)
    E=np.zeros((N,D),dtype=np.int64);I=np.zeros((2*k,N),dtype=np.int64);A=np.zeros((2*k+2*(S-1),D),dtype=np.int64)
    # Core mixed y,z arm rows, x_i*=(1,0), y*=z*=e0.
    for i in range(s):
        for a in range(1,S):
            A[2*k+a-1,i*d+a*S-1]=1
            A[2*k+(S-1)+a-1,i*d+a-1]=1
    for i in range(s):
        js=[j for j in range(s) if j!=i]
        colB=np.empty((k,S,S),dtype=np.int64);colVal=np.empty((k,S,d),dtype=np.int64)
        cys=np.empty((k,S),dtype=np.int64);czs=np.empty((k,S),dtype=np.int64);evals={}
        for t in range(k):
            hs=[int(ip[i,pi[j,t]]) for j in js];assert len(set(hs))==S and t not in hs
            du=np.array([(U[j,t]-U[i,t])%p for j in js]);dv=np.array([(V[j,t]-V[i,h])%p for j,h in zip(js,hs)])
            c=cys[t]=inv(dv,p)[0] # e0 row * B^{-1}
            vals=[]
            for a,(j,h) in enumerate(zip(js,hs)):
                H=evalH(du[a],dv[a],S)%p;den=pow(int(T[i,h]-T[i,t])%p,-1,p)
                vals.append(np.concatenate([-H,-T[i,h]*H])*den%p)
                colB[h,a]=du[a];colVal[h,a]=np.concatenate([H,T[i,t]*H])*den%p
                if (i,t) in idx and events[idx[i,t]][3]==j:evals[t]=H
            A[t,i*d:(i+1)*d]=(-T[i,t]*(c@np.array(vals)%p))%p
            A[t,i*d:i*d+L]=(A[t,i*d:i*d+L]-evalH(U[i,t],np.eye(S,dtype=int)[0],S))%p
        for h in range(k):
            c=czs[h]=inv(colB[h],p)[0];z=int(pi[i,h]);A[k+z,i*d:(i+1)*d]=(-T[i,h]*(c@colVal[h]%p))%p
            A[k+z,i*d:i*d+L]=(A[k+z,i*d:i*d+L]-evalH(np.eye(S,dtype=int)[0],V[i,h],S))%p
        for e,(g,t,h,j) in enumerate(events):
            if g!=i:continue
            a=js.index(j);lam=int(T0[i,t]);H=evals[t];E[e,i*d:(i+1)*d]=np.concatenate([H,lam*H])%p
            fac=-lam;den=int(direction[i,h]-direction[i,t]);assert abs(den)==1
            I[t,e]=-fac*int(cys[t,a])*den%p;I[k+pi[j,t],e]=fac*int(czs[h,a])*den%p
    # independent check on each individual 4x4 incidence block, and global evaluation plus core.
    for b,(i,j,t,h) in enumerate(rects):
        cols=slice(4*b,4*b+4);rows=[t,h,k+t,k+h]
        assert rank(I[rows,cols],p)==4
        assert np.count_nonzero(I[:,cols])==np.count_nonzero(I[rows,cols])
    core=A[2*k:];assert rank(np.vstack([E,core]),p)==D
    assert rank(np.vstack([I@E%p,core]),p)==D
    assert rank(A,p)==D
    return (D,N,len(rects),pi,T,U,V)


def direct(s,m,p,pi,T,U,V):
    """Literal full Jacobian, no strip elimination (only small control s=3)."""
    S=s-1;k=m-S;A=2*s;rows=[];IA=np.eye(A,dtype=np.int64);IB=np.eye(m,dtype=np.int64)
    def add(x,y,z):
        rows.extend(np.einsum('a,b,c->abc',e,y,z).reshape(-1) for e in IA)
        rows.extend(np.einsum('a,b,c->abc',x,e,z).reshape(-1) for e in IB)
        rows.extend(np.einsum('a,b,c->abc',x,y,e).reshape(-1) for e in IB)
    for i in range(s):
        for t in range(k):
            x=np.zeros(A,dtype=np.int64);x[2*i:2*i+2]=[1,T[i,t]];y=np.zeros(m,dtype=np.int64);z=y.copy();y[:S]=U[i,t];z[:S]=V[i,t];y[S+t]=1;z[S+pi[i,t]]=1;add(x,y,z)
    x=np.zeros(A,dtype=np.int64);x[::2]=1;add(x,IB[0],IB[0]);R=rank(rows,p);assert R==A*m*m;return R

if __name__=='__main__':
    for p in (10007,10009):
        for s in range(4,9):
            M=s**3-2*s*s+1
            for m in (M,M+1):
                for retry in range(20):
                    try: D,N,R,pi,T,U,V=test(s,m,p,202612070+s*100+m+retry);break
                    except (AssertionError,ValueError) as e:
                        print('RETRY',s,m,p,retry,repr(e),flush=True)
                else:raise RuntimeError((s,m,p,'retry limit'))
                print(f'p={p} s={s} m={m} r={s*(m-s+1)+1} residual={D} residues={N} rectangles={R} incidence/evaluation/actual_rank=PASS retries={retry}',flush=True)
                if s==3:print(f'DIRECT {2*s}x{m}x{m} rank={direct(s,m,p,pi,T,U,V)}',flush=True)
    print('PASS',flush=True)

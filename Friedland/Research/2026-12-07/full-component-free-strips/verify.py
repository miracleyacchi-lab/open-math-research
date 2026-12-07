"""Exact modular local and literal tangent tests, no floating point."""
import numpy as np
from fractions import Fraction as F
import sympy as sp


def elim(M,p,limit=None):
    M=np.asarray(M,dtype=np.int64).copy()%p
    n=M.shape[1] if limit is None else limit
    r=0
    for j in range(n):
        ix=np.flatnonzero(M[r:,j])
        if not len(ix):continue
        k=r+ix[0]; M[[k,r]]=M[[r,k]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,p)%p
        if r+1<len(M):M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j:j+1]*M[r:r+1,j:])%p
        r+=1
        if r==len(M):break
    return r,M[r:]

def inv(M,p):
    n=len(M); B=np.concatenate([M.copy()%p,np.eye(n,dtype=np.int64)],axis=1)
    for j in range(n):
        ix=np.flatnonzero(B[j:,j]);
        if not len(ix):raise ValueError('singular')
        k=j+ix[0];B[[j,k]]=B[[k,j]]; B[j]=B[j]*pow(int(B[j,j]),-1,p)%p
        v=B[:,j].copy();v[j]=0;B=(B-v[:,None]*B[j])%p
    return B[:,n:]

def gl(n,rng,p):
    while True:
        X=rng.integers(0,p,(n,n),dtype=np.int64)
        if elim(X,p)[0]==n:return X

def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()

def core_rows(a,h,g,marks,allarms=True):
    I=np.eye(a,dtype=np.int64);B=np.eye(h,dtype=np.int64);C=np.eye(g,dtype=np.int64)
    out=[]
    for x,y,z in marks:
        out.extend(tensor(e,y,z) for e in I)
        if allarms:
            out.extend(tensor(x,e,z) for e in B);out.extend(tensor(x,y,e) for e in C)
    return out

def block_rows(a,h,g,X,lam,mu,U,V,marks,p,heads):
    # Unknowns: scalar local c,P,Q for every j, then global core F.
    t=1+h+g; S=a*t; N=a*h*g; rows=[]
    for j in range(a):
        for i in range(a):
            if i==j:continue
            dl=int(lam[i]-lam[j]);dm=int(mu[i]-mu[j]);du=U[i]-U[j];dv=V[i]-V[j]
            row=np.zeros(S+N,dtype=np.int64);st=j*t
            row[st]=dl*dm;row[st+1:st+1+g]=dl*dv;row[st+1+g:st+t]=dm*du
            row[S:]=tensor(X[:,j],du,dv); rows.append(row%p)
    if heads:
        Xi=inv(X,p)
        for x,y,z in marks:
            xi=Xi@x%p
            for axis in range(4):
                row=np.zeros(S+N,dtype=np.int64)
                for j in range(a):
                    st=j*t; w=int(xi[j]);
                    if axis<2:
                        row[st+1:st+1+g]=w*(-int(lam[j]) if axis==0 else 1)*z
                        if axis==0:row[S:]-=w*tensor(X[:,j],U[j],z)
                    else:
                        row[st+1+g:st+t]=w*(-int(mu[j]) if axis==2 else 1)*y
                        if axis==2:row[S:]-=w*tensor(X[:,j],y,V[j])
                rows.append(row%p)
    return elim(rows,p,S)

def literal(a,b,c,points,p):
    I=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64);out=[]
    for x,y,z,full in points:
        out.extend(tensor(e,y,z) for e in I)
        if full:
            out.extend(tensor(x,e,z) for e in B);out.extend(tensor(x,y,e) for e in C)
    return elim(out,p)[0]

def random_case(a,h,g,q,k,p,seed,full=False):
    rng=np.random.default_rng(seed); b=h+2*q;c=g+2*q
    marks=[(rng.integers(1,p,a),rng.integers(1,p,h),rng.integers(1,p,g)) for _ in range(k)]
    rows=core_rows(a,h,g,marks,full); points=[]; free=0; L=[];R=[]
    for j in range(q):
        X=gl(a,rng,p);lam=rng.choice(p,a,replace=False);mu=rng.choice(p,a,replace=False)
        U=rng.integers(0,p,(a,h));V=rng.integers(0,p,(a,g))
        sr,tail=block_rows(a,h,g,X,lam,mu,U,V,marks,p,full);free+=a*(1+h+g)-sr
        rows.extend(tail[:,a*(1+h+g):]); XT=X.T;Xi=inv(XT,p)
        L.append(Xi@np.diag(lam)@XT%p);R.append(Xi@np.diag(mu)@XT%p)
        for i in range(a):
            y=np.zeros(b,dtype=np.int64);z=np.zeros(c,dtype=np.int64)
            y[:h]=U[i];z[:g]=V[i];y[h+2*j:h+2*j+2]=[1,lam[i]];z[g+2*j:g+2*j+2]=[1,mu[i]]
            points.append((X[:,i],y,z,True))
    for j in range(q):
        for l in range(q):
            if j!=l and elim((L[j]@R[l]-R[l]@L[j])%p,p)[0]!=a:raise ValueError('cross commutator singular')
    for x,y,z in marks:points.append((x,np.pad(y,(0,2*q)),np.pad(z,(0,2*q)),full))
    N=a*h*g;cr=elim(np.array(rows).reshape(-1,N),p)[0];red=free+N-cr
    direct=a*b*c-literal(a,b,c,points,p)
    assert red==direct,(red,direct)
    if not full:
        ell=a-2-h-g;pred=a*(max(0,h*g-k-q*max(ell,0))+q*max(-ell,0));assert red==pred,(red,pred)
    return red,free

def groups(h,g):
    # Explicit balanced partition: target 0, one U, one V; other groups 2+2 or 1+1.
    assert h==g
    out=[[0,1,h+1]];u=list(range(2,h+1));v=list(range(h+2,2*h+1))
    while len(u)>=2:out.append([u.pop(0),u.pop(0),v.pop(0),v.pop(0)])
    if u:out.append([u.pop(),v.pop()])
    return out

def insert(B, row, p):
    v=np.asarray(row,dtype=np.int64).copy()%p
    while True:
        ix=np.flatnonzero(v)
        if not len(ix):return
        j=int(ix[0])
        if j not in B:
            B[j]=v*pow(int(v[j]),-1,p)%p;return
        v[j:]=(v[j:]-v[j]*B[j][j:])%p

def structured(h,q,k,p,seed):
    a=2*h+1;rng=np.random.default_rng(seed);S=a*(1+2*h);N=a*h*h
    A=np.eye(a,dtype=np.int64);H=np.eye(h,dtype=np.int64)
    marks=[(A[:,l],H[:,l],H[:,l]) for l in range(k)]
    gr=groups(h,h);k0=len(gr); assert k>=k0
    rows=core_rows(a,h,h,marks,True);basis={}
    for row in rows:insert(basis,row,p)
    initial=N-len(basis)
    assert initial==a*h*h-k*(2*a-3)
    firstzero=None; retries=0;max_gain=0;previous=initial
    for b in range(q):
        while True:
            X=rng.integers(0,p,(a,a),dtype=np.int64)
            for l,G in enumerate(gr):X[:,G[-1]]=(marks[l][0]-X[:,G[:-1]].sum(axis=1))%p
            if elim(X,p)[0]!=a:retries+=1;continue
            lam=rng.choice(p,a,replace=False);mu=rng.choice(p,a,replace=False)
            U=np.zeros((a,h),dtype=np.int64);V=U.copy();U[1:h+1]=gl(h,rng,p).T;V[h+1:]=gl(h,rng,p).T
            sr,tail=block_rows(a,h,h,X,lam,mu,U,V,marks[:k0],p,True)
            if sr!=S:retries+=1;continue
            break
        for row in tail[:,S:]:insert(basis,row,p)
        remain=N-len(basis)
        max_gain=max(max_gain,previous-remain);previous=remain
        if remain==0 and firstzero is None:firstzero=b+1
    assert remain==0,(h,q,k,p,remain)
    return initial,firstzero,max_gain,retries

def determinants():
    L=[0,1,2,3,4];M=[0,2,5,9,4];U=[1,2];V=[3,4]
    def col(j,Y,Z):
        P=sum(Z[i]*(F((M[i]-M[j])*(L[0]-L[i]),L[i]-L[j]) if j in U else M[0]-M[i]) for i in V)
        Q=sum(Y[i]*(F((L[i]-L[j])*(M[0]-M[i]),M[i]-M[j]) if j in V else L[0]-L[i]) for i in U)
        return sp.Matrix([-L[j]*P,P,-M[j]*Q,Q])
    Y={1:1,2:0};Z={3:1,4:0}
    d=sp.Matrix.hstack(*[col(j,Y,Z) for j in [1,2,3,4]]).det();assert d==162
    Z={3:1,4:1}; C=sp.Matrix.hstack(*[col(j,Y,Z) for j in [0,2,4]])
    v=sum((Z[i]*f*sp.Matrix([-L[i],1,0,0])/(L[i]-L[2]) for i,f in [(3,1),(4,-1)]),sp.zeros(4,1))
    d2=C.row_join(v).det();assert d2==104
    print('rational determinants',d,d2)
    # Unequal group 3+1,1+3, using one coordinate outside the group.
    L=[0,1,2,3,4,5,6];M=[0,2,5,9,4,7,11]
    for U,V,G in [([1,2,3],[4,5],[1,2,3,4]),([1,2],[3,4,5],[1,3,4,5])]:
        Y={i:int(i==U[-1]) for i in U};Z={i:int(i==V[-1]) for i in V}
        d=sp.Matrix.hstack(*[col(j,Y,Z) for j in G]).det();assert d!=0;print('unequal determinant',G,d)

if __name__=='__main__':
    determinants()
    for p in [1009,1013]:
        for j,(a,h,g,q,k) in enumerate([(4,1,1,2,0),(5,1,2,2,1),(6,2,2,2,2),(7,1,3,2,1),(7,3,3,2,2),(5,2,3,1,2),(6,3,1,2,2),(7,2,4,2,2),(5,1,1,2,2),(6,1,3,1,0),(6,3,4,1,1),(7,4,4,1,2)]):
            for attempt in range(20):
                try: result=random_case(a,h,g,q,k,p,20261207+j+100*attempt);break
                except ValueError as e:print('retry partial',p,j,attempt,str(e))
            else:raise RuntimeError('retry exhausted')
            print('partial literal',p,a,h,g,q,k,'corank,free',result,flush=True)
        for h in [2,3,4,5,6]:
            a=2*h+1;k=(a+3)//4;D=a*h*h-k*(2*a-3)
            out=structured(h,D,k,p,20261207+h)
            print('structured full',p,'a,h,k,q',a,h,k,D,'initial,firstzero,maxgain,retries',out,flush=True)
        # Small actual full original Jacobians, not just local systems.
        for j,(a,h,g,q,k) in enumerate([(5,2,2,6,2),(7,3,3,4,3),(7,2,4,3,3),(5,2,2,4,2)]):
            for attempt in range(20):
                try: result=random_case(a,h,g,q,k,p,20261307+j+100*attempt,True);break
                except ValueError as e: print('retry full',p,j,attempt,str(e))
            else:raise RuntimeError('retry exhausted')
            print('full literal',p,a,h,g,q,k,'corank,free',result,flush=True)

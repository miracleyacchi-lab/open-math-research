"""Exact paired-pole construction replay; GF(p), no floating point."""
import numpy as np

def rr(A,p):
    A=np.array(A,dtype=np.int64).copy()%p; n,m=A.shape; P=[]
    for j in range(m):
        i=len(P); v=np.flatnonzero(A[i:,j]);
        if not len(v): continue
        h=i+int(v[0]); A[[i,h]]=A[[h,i]]; A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
        a=A[:,j].copy(); a[i]=0; A=(A-a[:,None]*A[i])%p; P.append(j)
        if len(P)==n: break
    return A,P

def rank(A,p): return len(rr(A,p)[1])
def null(A,p):
    R,P=rr(A,p); f=[j for j in range(R.shape[1]) if j not in P]; N=np.zeros((R.shape[1],len(f)),dtype=np.int64);N[f,np.arange(len(f))]=1;N[P,:]=-R[:len(P),f]%p;return N

def inv(A,p):
    n=len(A); R,P=rr(np.column_stack([A,np.eye(n,dtype=np.int64)]),p);assert P==list(range(n));return R[:,n:]

def core(s,p,rng):
    S=s-1;m=2*S;n=S;I=np.eye(m,dtype=np.int64)
    Y=rng.integers(0,p,(s,n,m));Z=rng.integers(0,p,(s,n,m));T=np.array([rng.choice(p,n,replace=False) for _ in range(s)])
    y=rng.integers(0,p,m);z=rng.integers(0,p,m);x=rng.integers(0,p,(s,2));N=[];QY=[];QZ=[]
    for i in range(s):
        qy=null(Y[i],p).T;qz=null(Z[i],p).T;assert len(qy)==len(qz)==S
        QY.append(qy);QZ.append(qz);assert np.any(qy@y%p) and np.any(qz@z%p) and np.any(x[i])
        ext=[np.outer(qy@Y[j,l]%p,qz@Z[j,l]%p).flatten() for j in range(s) if j!=i for l in range(n)]
        assert rank(ext,p)==S*S
        rows=[]
        for j in range(s):
            for l in range(n):
                yz=np.outer(Y[j,l],Z[j,l]);rows.extend([np.stack([yz,0*yz]),np.stack([0*yz,yz])])
                if j==i:
                    xx=np.array([1,T[i,l]]); rows.extend(np.einsum('a,b,c->abc',xx,e,Z[j,l]) for e in I);rows.extend(np.einsum('a,b,c->abc',xx,Y[j,l],e) for e in I)
        K=null(np.array(rows).reshape(-1,2*m*m),p);assert K.shape[1]==2*S*S
        yz=np.outer(y,z);R=np.array([np.stack([yz,0*yz]),np.stack([0*yz,yz])]).reshape(2,-1)@K%p
        assert rank(R,p)==2;N.append((K@null(R,p)%p).reshape(2,m,m,-1))
    return dict(s=s,S=S,m=m,n=n,Y=Y,Z=Z,T=T,y=y,z=z,x=x,N=N,QY=QY,QZ=QZ)

def layout(s):
    d=2*s*(s-2);D=s*d;k=4*((D+3)//4);L=k//4
    if s%2: shifts=[0,1,2]+[4*j+b for j in range(1,(s-3)//2+1) for b in (0,1)];near=[1,0,0]+[j+1 if j%2 else j-1 for j in range(3,s)]
    else: shifts=[4*j+b for j in range(s//2) for b in (0,1)];near=[i^1 for i in range(s)]
    assert len(shifts)==len(near)==s and len(set(shifts))==s and max(shifts)<k
    def add(t,u):return 4*((t//4+u//4)%L)+((t%4)^(u%4))
    def sub(t,u):return 4*((t//4-u//4)%L)+((t%4)^(u%4))
    events=[];start=0
    if s%2:
        cells=(d+3)//4;pairs=[(4*j+b,4*j+(b^2)) for j in range(cells) for b in (0,1)];events.extend((2,t,h) for t,h in pairs[:d//2]);start=cells
    pairs=[(4*j+b,4*j+(b^1)) for j in range(start,L) for b in (0,2)];idx=0
    for i in range(s):
        if s%2 and i==2:continue
        events.extend((i,t,h) for t,h in pairs[idx:idx+d//2]);idx+=d//2
    assert len(events)==D//2 and len({v for _,t,h in events for v in (t,h)})==D
    for i,t,h in events:
        assert sub(add(t,shifts[near[i]]),shifts[i])==h and sub(add(h,shifts[near[i]]),shifts[i])==t
    H=np.array([[[sub(add(t,shifts[j]),shifts[i]) for j in range(s) if j!=i] for t in range(k)] for i in range(s)])
    return d,D,k,near,events,H

def evalF(N,u,v,p):return np.einsum('abck,b,c->ak',N,u,v,optimize=True)%p

def check(s,p,rng):
    C=core(s,p,rng);d,D,k,near,events,H=layout(s);m=C['m'];S=s-1
    U=rng.integers(0,p,(s,k,m));V=rng.integers(0,p,(s,k,m));T0=[];dir=np.zeros((s,k),dtype=np.int64)
    for i in range(s):
        avail=np.array([v for v in range(0,p-1,2) if v not in C['T'][i] and v+1 not in C['T'][i]]);T0.append(rng.choice(avail,k,replace=False))
    T0=np.array(T0); owner={}
    for i,t,h in events:
        T0[i,h]=T0[i,t];dir[i,h]=1;owner[t]=(i,h);owner[h]=(i,t)
    # All other slopes distinct, and no collision with core at a legal nonzero epsilon.
    legal=[]
    for eps in range(1,p):
        T=(T0+eps*dir)%p
        if all(len(set(np.concatenate([T[i],C['T'][i]])))==k+C['n'] for i in range(s)):legal.append(eps)
        if len(legal)==2:break
    assert legal
    residue=np.zeros((D,D),dtype=np.int64);rows=sorted(owner);coeffs={};Hs={}
    for i in range(s):
        js=[j for j in range(s) if j!=i];N=C['N'][i];colB=np.empty((k,S,S),dtype=np.int64)
        for t in range(k):
            du=[(U[j,t]-U[i,t])%p for j in js];dv=[(V[j,t]-V[i,h])%p for j,h in zip(js,H[i,t])]
            B=np.array([C['QZ'][i]@v%p for v in dv]);c=C['QZ'][i]@C['z']%p@inv(B,p)%p
            for e,h in enumerate(H[i,t]):colB[h,e]=C['QY'][i]@du[e]%p
            if t in owner:
                coeffs[i,t]=c;Hs[i,t]=np.array([evalF(N,u,v,p) for u,v in zip(du,dv)])
            if t in owner and owner[t][0]==i:
                h=owner[t][1];e=js.index(near[i]);assert H[i,t,e]==h and c[e]!=0
                lam=int(T0[i,t]);w=np.array([-lam,1]);assert int(C['x'][i]@w)%p
                # det(F,w)=F_0+lambda F_1; sign and nonzero factors do not affect independence.
                residue[rows.index(t),i*d:(i+1)*d]=(Hs[i,t][e,0]+lam*Hs[i,t][e,1])%p
        for B in colB: assert rank(B,p)==S
    assert rank(residue,p)==D
    # Literal mixed y-arm on the same fixed selected rows at nonzero epsilon.
    best=0
    for eps in legal:
        T=(T0+eps*dir)%p;A=np.zeros((D,D),dtype=np.int64)
        for rr0,t in enumerate(rows):
            for i in range(s):
                lam=int(T[i,t]);w=np.array([-lam,1]);c=coeffs[i,t]; HH=Hs[i,t];v=np.zeros(d,dtype=np.int64)
                for e,h in enumerate(H[i,t]):
                    mu=int(T[i,h]);v=(v-c[e]*((HH[e,0]+mu*HH[e,1])%p)*pow((mu-lam)%p,-1,p))%p
                A[rr0,i*d:(i+1)*d]=((C['x'][i]@w)*v-C['x'][i]@evalF(C['N'][i],U[i,t],C['z'],p))%p
        best=max(best,rank(A,p))
        if best==D:break
    assert best==D
    return D,k,eps,2*s-2+k,2*s-2+k+s

if __name__=='__main__':
    for p in (10007,10009):
        for s in (3,4,5,6):
            rng=np.random.default_rng(20261207+s)
            for trial in range(100):
                try: D,k,eps,seed,tail=check(s,p,rng);break
                except AssertionError:pass
            else:raise RuntimeError((s,p,'retry limit'))
            print(f'p={p} s={s} residual={D} block={k} residue_rank={D} actual_rank={D} epsilon={eps} seed={seed} all_widths_from={tail} retries={trial}',flush=True)
    print('PASS')

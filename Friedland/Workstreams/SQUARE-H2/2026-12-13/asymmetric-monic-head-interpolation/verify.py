"""Exact modular tests of the monic interpolation normal form for two-wide heads."""
import numpy as np
P=1009

def rref(A,n):
    A=np.array(A,dtype=np.int64,copy=True)%P; piv=[]; t=0
    for j in range(n):
        ii=np.flatnonzero(A[t:,j])
        if not len(ii): continue
        i=t+ii[0]; A[[i,t]]=A[[t,i]]; A[t]=A[t]*pow(int(A[t,j]),-1,P)%P
        v=A[:,j].copy(); v[t]=0; A=(A-v[:,None]*A[t])%P
        piv.append(j); t+=1
        if t==len(A): break
    return A,piv

def null(A,n):
    R,p=rref(np.array(A,dtype=np.int64).reshape(-1,n),n); f=[i for i in range(n) if i not in p]
    K=np.zeros((n,len(f)),dtype=np.int64); K[f,np.arange(len(f))]=1
    if p: K[p,:]=-R[:len(p),f]%P
    return K

def product(ts):
    f=np.array([1],dtype=np.int64)
    for t in ts: f=np.pad(f,(1,0))-t*np.pad(f,(0,1)); f%=P
    return f

def divided(t,e): return np.array([pow(int(t),e-1-j,P) for j in range(e)],dtype=np.int64)

def core(a,h,k):
    nodes=[pow(11,i,P) for i in range(k)]; s=h-1
    assert len(set(nodes))==len(set(pow(t,s,P) for t in nodes))==k
    assert k<=s*s+1
    Y=np.array([[pow(t,j,P) for j in range(h)] for t in nodes],dtype=np.int64).reshape(k,h)
    Z=np.array([[pow(t,s*j,P) for j in range(h)] for t in nodes],dtype=np.int64).reshape(k,h)
    K=[]
    for i in range(a):
        vs=[]
        if i>=k:
            for j in range(h-1):
                v=np.zeros((h,h),dtype=np.int64); v[s,j]=1;v[0,j+1]=-1;vs.append(v)
            f=product(nodes)
            for j in range(s*h-k+1):
                v=np.zeros((h,h),dtype=np.int64)
                for e,x in enumerate(f):
                    d=e+j; w=min(h-1,d//s);v[d-s*w,w]=x
                vs.append(v)
        else:
            t=nodes[i];z=pow(t,s,P);f=product(nodes[:i]+nodes[i+1:])
            for j in range(s*s-k+1):
                v=np.zeros((h,h),dtype=np.int64)
                for e,x in enumerate(f):
                    d=e+j;u,w=d%s,d//s
                    v[u+1,w+1]+=x;v[u,w+1]-=t*x;v[u+1,w]-=z*x;v[u,w]+=t*z*x
                vs.append(v)
        K.append(np.array(vs,dtype=np.int64).reshape(len(vs),h*h).T%P)
    sizes=[v.shape[1] for v in K]; N=sum(sizes); W=np.zeros((a,h,h,N),dtype=np.int64); j=0
    for i,v in enumerate(K): W[i,:,:,j:j+sizes[i]]=v.reshape(h,h,-1); j+=sizes[i]
    assert N==a*h*h-k*(a+2*h-2)
    return Y,Z,W,sizes

def vandermonde(xs):
    a=len(xs);X=np.array([[pow(int(t),j,P) for j in range(a)] for t in xs],dtype=np.int64)
    cols=[]
    for i,t in enumerate(xs):
        f=product([u for j,u in enumerate(xs) if j!=i]);den=sum(int(x)*pow(int(t),j,P) for j,x in enumerate(f))%P
        cols.append(f*pow(den,-1,P)%P)
    inv=np.array(cols,dtype=np.int64).T
    assert np.array_equal(X@inv%P,np.eye(a,dtype=np.int64))
    return X,inv

def normal(X,inv,ts,ep,eq,Y,Z,W,s=1):
    a,h,_,N=W.shape;k=len(Y); E=a*max(0,2*h+2-a); f=E//a; D=N+E
    rows=[]; R=[]; C=[]; Fs=[]; ys=[]; zs=[]
    for i,t in enumerate(ts):
        F=np.einsum('j,jbcn->bcn',X[i],W)%P; Fs.append(F)
        yp=np.array([pow(int(t),e,P) for e in ep]); zp=np.array([pow(int(t),e,P) for e in eq]); ys.append(yp);zs.append(zp)
        G=np.zeros((4*h+1,D),dtype=np.int64)
        for u,e in enumerate(ep):
            for v,g in enumerate(eq):
                coeff=np.convolve(divided(t,e),divided(t,g))%P
                G[:len(coeff),E:]=(G[:len(coeff),E:]+coeff[:,None]*F[u,v])%P
        G=-G%P; Pi=product([v for j,v in enumerate(ts) if j!=i]); deg=a-1
        for j in range(len(G)-1,deg-1,-1): G[j-deg:j+1]=(G[j-deg:j+1]-Pi[:,None]*G[j])%P
        if deg>2*h+1: rows.extend(G[2*h+1:deg])
        H=np.zeros((2*h+1,D),dtype=np.int64); H[:min(deg,2*h+1)]=G[:min(deg,2*h+1)]
        for j in range(f): H[j:j+len(Pi),i*f+j]=Pi
        # Triangular change of basis from monomials to divided differences.
        rr=np.zeros((h,D),dtype=np.int64); cc=rr.copy()
        mult=divided(t,s)
        terms=[(len(mult)-1,mult,None,0)]+[(e+s-2,np.convolve(mult,divided(t,e))%P,cc,u) for u,e in enumerate(ep)]+[(e-1,divided(t,e),rr,u) for u,e in enumerate(eq)]
        assert sorted(t0[0] for t0 in terms)==list(range(2*h+1))
        for deg0,poly,out,idx in sorted(terms,key=lambda item:item[0],reverse=True):
            v=H[deg0].copy(); H[:len(poly)]=(H[:len(poly)]-poly[:,None]*v)%P
            if out is not None:out[idx]=v
        assert not np.any(H)
        R.append(rr);C.append(cc)
    for j in range(k):
        for side in (0,1):
            v=np.zeros(D,dtype=np.int64); w=v.copy()
            for i,t in enumerate(ts):
                alpha=inv[j,i]; F=Fs[i]
                if side==0:
                    z=Z[j]; u=z@R[i]%P; co=ys[i]@np.einsum('bcn,c->bn',F,z)%P
                else:
                    y=Y[j]; u=y@C[i]%P; co=zs[i]@np.einsum('bcn,b->cn',F,y)%P
                v=(v+alpha*u)%P; w=(w-alpha*pow(int(t),1 if side==0 else s,P)*u)%P; w[E:]=(w[E:]-alpha*co)%P
            rows.extend([v,w])
    M=np.array(rows,dtype=np.int64).reshape(-1,D); R0,p=rref(M,E)
    if len(p)!=E: return None,E
    S=R0[E:,E:]; S=S[np.any(S,axis=1)]
    return S,E

def literal(X,ts,ep,eq,Y,Z,W,s=1):
    a,h,_,N=W.shape; H=h+2; bd=[(i,j,l) for i in range(a) for j in range(H) for l in range(H) if j<2 or l<2]; B=len(bd); rows=[]
    def row(t):
        return np.r_[np.array([t[i,j,l] for i,j,l in bd]),np.einsum('ibc,ibcn->n',t[:,2:,2:],W)]%P
    for i,t in enumerate(ts):
        y=np.array([1,t]+[pow(int(t),e,P) for e in ep]); z=np.array([1,pow(int(t),s,P)]+[pow(int(t),e,P) for e in eq]); x=X[i]
        for u in range(a): rows.append(row(np.einsum('i,j,k->ijk',np.eye(a,dtype=np.int64)[u],y,z)))
        for u in range(H):
            e=np.eye(H,dtype=np.int64)[u];rows.append(row(np.einsum('i,j,k->ijk',x,e,z))); rows.append(row(np.einsum('i,j,k->ijk',x,y,e)))
    for i in range(len(Y)):
        for j in range(2):
            x=np.eye(a,dtype=np.int64)[i]; e=np.eye(H,dtype=np.int64)[j]
            rows.append(row(np.einsum('i,j,k->ijk',x,e,np.r_[0,0,Z[i]]))); rows.append(row(np.einsum('i,j,k->ijk',x,np.r_[0,0,Y[i]],e)))
    R,p=rref(rows,B)
    if len(p)!=B:return None
    return R[B:,B:][np.any(R[B:,B:],axis=1)]

def run():
    # selected profiles from pinned diagonal-stack/inputs.json; deterministic new factors
    cases=[(8,10,4),(9,9,3),(9,10,4),(10,10,4),(11,12,4),(12,145,5),(13,258,6),(11,441,5),(9,217,5),(13,781,7),(23,26,8)]
    assert __debug__
    for a,m,h in cases:
        r=(a*m*m+a+2*m-3)//(a+2*m-2); q=(m-h)//2; k=r-a*q; d=a*(a-2*h-2)+4*k
        assert q*d>=a*h*h-k*(a+2*h-2)
        Y,Z,W,sizes=core(a,h,k); N=sum(sizes); rng=np.random.default_rng(a*10000+m); pool=[]; comparison=0
        # Try at most ceil(n0/d)+2 templates, then independently scaled heads.
        L=(max(sizes)+d-1)//d; target=q if (a,m)==(23,26) else min(q,L+2)
        for attempt in range(target*3):
            xs=rng.choice(np.arange(1,P),a,replace=False); X,inv=vandermonde(xs); ts=rng.choice(np.arange(1,(P+1)//2),a,replace=False); s=2
            e=rng.permutation(np.arange(2,2*h+1)).tolist(); ep,eq=e[:h],[1]+[v+1 for v in e[h:]]
            S,E=normal(X,inv,ts,ep,eq,Y,Z,W,s)
            if attempt==0:
                U=literal(X,ts,ep,eq,Y,Z,W,s); assert (S is None)==(U is None)
                if S is not None:
                    assert len(rref(S,N)[1])==len(rref(U,N)[1])==len(rref(np.vstack([S,U]),N)[1]);comparison=1
            if S is not None: pool.append(S)
            if len(pool)>=target:break
        rank=0
        if pool:
            weights=rng.integers(1,P,(q,a)); stack=np.vstack([pool[i%len(pool)]*np.repeat(weights[i],sizes)%P for i in range(q)]); rank=len(rref(stack,N)[1])
        print(f'{a} {m} h={h} k={k} d={d} N={N} E={E} templates={len(pool)} rank={rank} literal_compare={comparison}',flush=True)
if __name__=='__main__':run()

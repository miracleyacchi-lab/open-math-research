"""Exact marked-chart packet checks for the first negative layer (not literal full tensor ranks)."""
import hashlib
import numpy as np
P=1009
def rr(A):
    A=A.copy()%P
    r=0
    for c in range(A.shape[1]):
        piv=np.flatnonzero(A[r:,c])
        if len(piv)==0: continue
        j=r+int(piv[0])
        A[[r,j]]=A[[j,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        A[r+1:]=(A[r+1:]-A[r+1:,c,None]*A[r])%P
        r+=1
        if r==A.shape[0]: break
    return r
def test(a,b,q,seed):
    f=a+2
    k=(q+1)//2
    groups=[]
    side=[]
    v=[]
    for i in range(q+1):
        side.extend([int(i>k)]*2)
        groups.extend([4*int(i>k)+2*(i%2),4*int(i>k)+2*(i%2)+1])
        v.extend([0,1])
    extras=b-len(groups)
    groups += [0]*extras; side += [0]*extras; v += [0]*extras
    special={}
    for i in [k+1]+([1] if q%2 else []):
        j=next(2*s for s in range(q+1) if s not in (i,i-1) and 2*s not in special.values())
        special[i]=j; groups[j]=max(groups)+1
    while max(groups)+1<f:
        j=next(j for j,g in enumerate(groups) if groups.count(g)>1)
        groups[j]=max(groups)+1
    assert len(set(groups))==f
    groups=np.array(groups)
    U=np.eye(f,dtype=np.int64)[groups].T
    v=np.array(v)
    ts=np.arange(1,q+2,dtype=np.int64)
    t=np.concatenate((np.repeat(ts,2),np.arange(q+2,q+2+extras,dtype=np.int64)))
    rng=np.random.default_rng(seed)
    phis=rng.choice(np.arange(1,P),q+1+extras,replace=False)
    phi=np.concatenate((np.repeat(phis[:q+1],2),phis[q+1:]))
    x=np.stack(((t*t+v*phi)%P,t,v,np.ones(b,dtype=np.int64)),axis=1)
    zz=np.zeros(b,dtype=np.int64)
    ja,jb=[j for j in range(b) if not v[j] and j not in special.values()][:2]
    zz[ja]=1;zz[jb]=-1
    M0=np.outer(zz,np.eye(b,dtype=np.int64)[ja])
    N=np.zeros((b,b),dtype=np.int64)
    Q=[]; first=[]
    for i in range(1,q+1):
        p,j=2*i,2*i+1
        inactive={int(groups[z]) for z in [p,j,p-2,j-2]}
        assert len(inactive)==4
        active=[z for z in range(f) if z not in inactive]
        R=np.zeros(f,dtype=np.int64)
        if i in special:
            R[groups[special[i]]]=1
        else:
            for u in range(b):
                if v[u] and side[u]!=side[p]:
                    R[groups[u]]=1
        assert not any(R[z] for z in inactive)
        nz=np.flatnonzero(R[active])
        assert len(nz)
        i0=int(nz[0])
        T=np.delete(np.eye(len(active),dtype=np.int64),i0,axis=0)
        T[:,i0]=-T@R[active]
        assert rr(T)==a-3 and not np.any((T@R[active])%P)
        beta=np.zeros(b,dtype=np.int64)
        d=np.zeros(b,dtype=np.int64)
        for u in range(b):
            if u in (p,j): continue
            beta[u]=-(t[p]+t[u]+int(v[u])*(int(phi[p])-int(phi[u]))*pow(int(t[p]-t[u]),-1,P))%P
        for gg,c in zip(active,T[0]):
            u=next((u for u in range(b) if groups[u]==gg and beta[u]),None)
            if u is None: return None
            d[u]=(int(c)*pow(int(beta[u]),-1,P))%P
        d[p]=-d.sum()
        N[:,j]=-d
        first.append((i,active,beta,T,R[active]))
        r=R@U
        q1=beta*r%P
        q2=-phi[p]*r%P
        F=np.stack((r,q1,q2,-(x[:,0]*r+t*q1+v*q2)%P),axis=0)
        assert not np.any((x.T*F).sum(axis=0)%P)
        assert not np.any(F[:,[p,j]]%P)
        assert not np.any((x[[p,j]]@F)%P)
        assert int(x[p-2]@F[:,j-2])%P==int(x[j-2]@F[:,p-2])%P==0
        assert int(q1@zz)%P==0 
        Q.append(q1)
    Q=np.array(Q)
    if rr(np.vstack((Q,np.ones(b,dtype=np.int64))))!=q+1:return None
    for k in range(1,q+3):
        M=(M0+k*N)%P
        assert np.all((M@zz-zz)%P==0) and not np.any(M.sum(axis=0)%P)
        ok=True
        for i,active,beta,T,rvec in first:
            e=np.eye(b,dtype=np.int64)[2*i]-np.eye(b,dtype=np.int64)[2*i+1]
            assert np.all((U[active]@(beta*((M-M0)@e))-k*T[0])%P==0)
            donor=U[active]@(beta*(M@e))%P
            assert int(donor@rvec)%P==0
            if rr(np.vstack((donor,T[1:])))!=a-3: ok=False
        if not ok:continue
        H=Q@(np.eye(b,dtype=np.int64)-M)%P
        if rr(np.vstack((H,np.ones(b,dtype=np.int64))))==q+1:
            return k,hashlib.sha256(H.astype("<u2",copy=False).tobytes()).hexdigest()
    return None

for a,b in [(9,66),(9,68),(11,102),(11,104),(15,198)]:
    c=((a-2)*b-3*a+5)//2
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    J=r-2*c
    assert a*b-r==2*L+1 and J==a-2
    for q in {c//J,(c+J-1)//J}:
        assert q>=6 and 2*q+2<=b
        for seed in range(711,751):
            ans=test(a,b,q,seed)
            if ans is not None: break
        else:raise RuntimeError((a,b,c,q))
        print(a,b,c,r,J,q,seed,*ans)
print("PASS: ten reduced packet ranks, exact GF(1009); no complete primal rank claimed.")

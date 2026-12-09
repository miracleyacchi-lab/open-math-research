"""Two successive actual boundary-growth steps with three fixed pivots.
Pass the retained odd-own-double-pole/verify.py path as argv[1].
The second step uses a predeclared perturbation of the first completed factors,
not an assertion that the unperturbed spare labels are generic. No resampling.
"""
import sys, importlib.util
from pathlib import Path
import numpy as np
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent.parent/'odd-own-double-pole'/'verify.py'
spec=importlib.util.spec_from_file_location('prior',path)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
arr,rr,ker,rank,grad=v.arr,v.rr,v.ker,v.rank,v.grad


def normals(y,z,t,d,own,p):
    r,a=y.shape;b=z.shape[1]
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1];assert H==a*b-r
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    out=[]
    for group in own:
        T=np.concatenate([np.c_[x[0]*G[j],x[1]*G[j]] for j,x in zip(group,X)],axis=0)
        K=ker(T,p);assert K.shape[1]==d,(group,p,K.shape)
        out.append(np.stack([(V@K[:H]%p).T.reshape(d,a,b),(V@K[H:]%p).T.reshape(d,a,b)],axis=1))
    return out


def stage(y,z,own,rec,pivots,x,t,d,p,key):
    r,a=y.shape;b=z.shape[1];n=len(own)-1;k=len(rec);h=len(pivots)
    assert b==t+1 and t%2==0 and d%k==0
    s=d//k;E=b-t//2;X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    I=np.eye(2,dtype=np.int64);C=np.bincount(np.arange(s)%h,minlength=h)*k
    for j in range(1,h+1):assert sum(sorted(C,reverse=True)[:j])<=t-1+j*(a-t-1)
    N=normals(y,z,t,d,own,p)
    def evaluate(F,i,Y,Z):
        return np.concatenate([grad(F,Y[j],Z[j],x[l,i],p) for l,j in enumerate(rec)],axis=0)
    old=rank(np.concatenate([evaluate(F,i,y,z) for i,F in enumerate(N[:n])],axis=1),p)
    assert old==n*d,('old',old,n*d)
    U=arr(key+':u',(s,E,a));Z=arr(key+':z',(s,E,b));vel=np.zeros_like(Z)
    for l in range(s):
        Z[l,0]=z[pivots[l%h]]
        for j in range(k):
            Z[l,j+1]=z[own[-1][j]]-Z[l,0]
            vel[l,j+1]=arr(key+f':v:{l}:{j}',(b,))
    def matrix(i,l,Zcur):
        rows=[];rhs=[];F=N[i]
        for xx,j in zip(X,own[i]):
            rows.append(np.einsum('i,b->ib',xx,z[j]).ravel());rhs.append(np.zeros(d,np.int64))
        for u,zz in zip(U[l],Zcur[l]):
            for xx in I:
                rows.append(np.einsum('i,b->ib',xx,zz).ravel());rhs.append(-np.einsum('i,diab,a,b->d',xx,F,u,zz))
        return np.array(rows,np.int64)%p,np.array(rhs,np.int64)%p
    leads=[]
    for l in range(s):
        for i in range(n+1):
            T,R=matrix(i,l,Z);K=ker(T,p);M=ker(T.T,p)
            defect=k if i==n else 0
            assert K.shape==M.shape==(2*b,defect),(key,p,l,i,K.shape,M.shape)
            if not defect:continue
            T1,_=matrix(i,l,Z+vel);D=M.T@((T1-T)%p)@K%p
            Di,pi=rr(np.c_[D,np.eye(k,dtype=np.int64)],p);assert pi==list(range(k))
            W=np.array([np.einsum('i,ibh,b->h',x[j,n],K.reshape(2,b,k),z[rrr]) for j,rrr in enumerate(rec)])%p
            assert rank(W,p)==k
            leads.append(W@Di[:,k:]%p@M.T%p@R%p)
    assert rank(np.vstack(leads),p)==d
    print('rolling pole',key,p,'rank',d,'old',old,'pivot slots',C.tolist(),flush=True)
    first=None
    for tau in (1,2):
        Z1=Z+tau*vel;Yn=np.zeros((s*E,s),np.int64)
        for l in range(s):Yn[l*E:(l+1)*E,l]=1
        YY=np.vstack([np.c_[y,np.zeros((r,s),np.int64)],np.c_[U.reshape(s*E,a),Yn]])
        ZZ=np.vstack([z,Z1.reshape(s*E,b)])
        assert len(YY)==len(ZZ)==(a+s)*b-(t*(a+s+b-2)+d)//2
        Fnew=[]
        for i,F in enumerate(N):
            ext=[]
            for l in range(s):
                T,R=matrix(i,l,Z1);Q,pi=rr(np.c_[T,R],p);assert pi==list(range(2*b))
                ext.append(Q[:,-d:].T.reshape(d,2,b))
            FF=np.concatenate([F,np.stack(ext,axis=2)],axis=2)%p
            assert not np.any(np.einsum('diab,ja,jb->dji',FF,YY,ZZ)%p)
            for xx,j in zip(X,own[i]):
                assert not np.any(np.einsum('i,diab,b->da',xx,FF,ZZ[j])%p)
                assert not np.any(np.einsum('i,diab,a->db',xx,FF,YY[j])%p)
            Fnew.append(FF)
        assert rank(np.concatenate([evaluate(F,i,YY,ZZ) for i,F in enumerate(Fnew)],axis=1),p)==(n+1)*d
        print('rolling extension',key,p,tau,'rank',(n+1)*d,flush=True)
        if tau==1:first=(YY,ZZ)
    return first

if __name__=='__main__':
    t,d,a,b,k,h=8,20,14,9,2,3;r=a*b-(t*(a+b-2)+d)//2
    y=arr('boundary-roll:y',(r,a));z=arr('boundary-roll:z',(r,b))
    own=[list(range(i*t,(i+1)*t)) for i in range(3)];rec=[r-2,r-1];pivots=[24,25,26]
    x=arr('boundary-roll:x',(k,4,2));x[:,:2,:]=0;x[0,0]=x[1,1]=[1,t+1]
    for p in (1009,1013):
        YY,ZZ=stage(y,z,own,rec,pivots,x[:,:3],t,d,p,'stage1')
        # The same predetermined integer perturbation is used at both primes.
        YY=YY+arr('boundary-roll:dy',YY.shape);ZZ=ZZ+arr('boundary-roll:dz',ZZ.shape)
        stage(YY,ZZ,own+[list(range(r,r+t))],rec,pivots,x,t,d,p,'stage2')

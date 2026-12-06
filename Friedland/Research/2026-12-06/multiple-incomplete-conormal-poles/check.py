"""Exact multiple-incomplete-row pole witnesses; replay with NumPy and Numba."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent.parent
old=root/'sharp-multidimensional-poles'
if not old.exists():old=root/'friedland-recovered-poles'
sys.path.insert(0,str(old))
from verify import rank,null,inverse,ev,pp,shift,solve,diagop,grouped

def setup(u,v,d,l,p):
    assert 4<=u<=v and d>=u and l>u and (l-1)*d<=u+v-2
    left=d-1;ds=[]
    while left:
        a=min(left,u-2);ds.append(a+1);left-=a
    b=len(ds);m=v-1;h=max(0,(l-1)*d-(v-2))
    assert m-b>=l and sum(x-1 for x in ds)==d-1
    ts=np.arange(1,l+1,dtype=np.int64)
    E=[];Y0=[]
    for a,db in enumerate(ds):
        aux=np.arange(l+2+a*(u+1),l+2+a*(u+1)+db,dtype=np.int64)
        E.append(np.array([ev(s,u,p) for s in aux]));Y0.append(np.array([shift(pp(aux,u,p),j,u) for j in range(u-db)]))
    Y=[]
    for i,ti in enumerate(ts):
        tk=ts[(i+1)%l];q=pp([ti],u,p)
        Y.append(np.array([pp([ti,tk],u,p),q]+[shift(q,j,u) for j in range(2,u-1)]))
    bases=[(0,1) for _ in ds];extra=[{} for _ in ds]
    if u==4 and h==u and l==u+1:
        assert b>=2
        extra[0]={2:[3],3:[1],4:[1]};bases[1]=(2,3);extra[1]={0:[1]}
    else:
        H=min(h,u-3);K=h-H;high=[[j] for j in range(3,3+H)]
        if h>l-2:
            assert h==u and l==u+1 and len(high)>=2
            high=[high[0]+high[1]]+high[2:]
        extra[0]={i+2:j for i,j in enumerate(high)}
        for i in range(2+len(high),2+len(high)+K):extra[0][i]=[1]
    assert sum(sum(len(J) for J in z.values()) for z in extra)==h
    survivors=[];assigned=[]
    for a,db in enumerate(ds):
        Z=[null((E[a]@Yi[0]%p)[None,:],p)@E[a]%p for Yi in Y];f,g=bases[a];ss=[]
        for i,Zi in enumerate(Z):
            if i==f:keep=np.eye(db-1,dtype=np.int64)
            elif i==g:
                z=next(j for j,row in enumerate(Zi) if row@Y[f][0]%p);keep=np.eye(db-1,dtype=np.int64)[[z]]
            elif i in extra[a]:
                J=[1 if j==1 else j-1 for j in extra[a][i]];B=Zi@Y[i][J].T%p
                idx=next(ids for ids in combinations(range(db-1),len(J)) if rank(B[list(ids)],p)==len(J));keep=np.eye(db-1,dtype=np.int64)[list(idx)]
            else:keep=np.zeros((0,db-1),dtype=np.int64)
            ss.append(keep@Zi%p)
            for L in null(keep,p):
                V=solve(np.vstack([Zi,ev(ts[i],u,p)]),np.r_[L,0],p);f0=Y[i][0];B=[(V-f0)%p,(V-2*f0)%p]
                for row in Y[i]:
                    if rank(np.array(B+[row]),p)>len(B):B.append(row)
                    if len(B)==u-1:break
                assert len(B)==u-1
                eig=np.r_[2,1,np.arange(3,u)];assert np.array_equal(diagop(np.array(B),eig,p)@f0%p,V)
                assigned.append((a,i,np.array(B),eig))
        survivors.append(ss)
    assert len(assigned)<=m-b-l and sum(len(z) for ss in survivors for z in ss)==sum(ds)+h
    for T in range(1,u+5):
        cs=np.zeros((b,l,u-1),dtype=np.int64)
        for a in range(b):
            for i,J in extra[a].items():
                for j in J:cs[a,i,1 if j==1 else j-1]=1 if j==1 else T
        rows=[]
        for a in range(b):
            for i,Z in enumerate(survivors[a]):
                if not len(Z):continue
                k=(i+1)%l;ai=cs[a,i,1];ak=cs[a,k,1]
                J=(-Z@diagop(Y[i],cs[a,i],p)-((ak-ai)*(Z@Y[i][1])*pow(int((ts[i]-ts[k])%p),-1,p)+ak*Z[:,0])[:,None]*ev(ts[i],u,p))%p
                R=np.zeros((len(Z),(b+1)*u),dtype=np.int64);R[:,a*u:(a+1)*u]=Z;R[:,b*u:]=J;rows.extend(R)
        if rank(np.array(rows),p)==len(rows):break
    else:raise RuntimeError(('jet failed',u,v,d,l,p))
    return ds,ts,E,Y0,Y,assigned,cs,h,T

def witness(u,v,d,l,p,rng):
    ds,ts,E,Y0,Y,assigned,cs,h,T=setup(u,v,d,l,p)
    m=v-1;b=len(ds);hd=u+sum(ds)+m-b;offsets=u+np.r_[0,np.cumsum(ds)];lo=int(offsets[-1]);assert hd==u+v-2+d
    for attempt in range(1,21):
        delta,eps,eta=map(int,rng.integers(1,p,3));tall=list(ts);Yall=[];Aall=[]
        for i,Yi in enumerate(Y):
            Yi=Yi.copy();Yi[0]=(Yi[0]+delta*Yi[1])%p;Yall.append(Yi)
            Aall.append(eta*cs[:,i]*np.arange(u-1)%p)
        for j,(a,i,Yi,eig) in enumerate(assigned,1):
            tnew=(ts[i]+eps*j)%p;tall.append(tnew);YY=[]
            for y in Yi:
                g=np.zeros(u-1,np.int64);g[-1]=y[-1]
                for k in range(u-2,0,-1):g[k-1]=(y[k]+ts[i]*g[k])%p
                assert np.array_equal(np.convolve(g,[-ts[i],1])%p,y)
                YY.append(np.convolve(g,[-tnew,1])%p)
            A=np.zeros((b,u-1),np.int64);A[a]=eig;Yall.append(np.array(YY));Aall.append(A)
        while len(Yall)<m-b:
            tt=int(rng.integers(1,p));tall.append(tt);root=pp([tt],u,p)
            Yall.append(np.array([shift(root,j,u) for j in range(u-1)]));Aall.append(np.zeros((b,u-1),np.int64))
        if len(set(tall))!=m-b:continue
        if any(ev(tall[k],u,p)@Yall[i][0]%p==0 for i in range(l) for k in range(m-b) if k!=i):continue
        H=np.zeros((hd,v,u),np.int64);H[:u,m]=np.eye(u,dtype=np.int64);X=[];YY=[];ids=[]
        for a,(db,Ya) in enumerate(zip(ds,Y0)):
            B=np.vstack([Ya,np.eye(u,dtype=np.int64)[:db]]).T
            D=(B@np.diag(np.r_[np.arange(1,u-db+1),np.zeros(db,dtype=np.int64)])%p)@inverse(B,p)%p
            H[:u,a]=-D%p;H[offsets[a]:offsets[a+1],a]=E[a]
            for j,y in enumerate(Ya):
                x=np.zeros(v,np.int64);x[a]=1;x[m]=j+1;X.append(x);YY.append(y)
        for k,(Ya,A) in enumerate(zip(Yall,Aall)):
            D=diagop(Ya,np.arange(1,u),p);hrow=-H[:,m]@D%p
            for a in range(b):hrow=(hrow-H[:,a]@diagop(Ya,A[a],p))%p
            H[:,b+k]=hrow;H[lo+k,b+k]=ev(tall[k],u,p)
            for j,y in enumerate(Ya):
                x=np.zeros(v,np.int64);x[b+k]=1;x[m]=j+1;x[:b]=A[:,j]
                if k<l and j==0:ids.append(len(X))
                X.append(x);YY.append(y)
        X,YY=np.array(X),np.array(YY);assert len(X)==u*v-u-v+2-d
        K=[]
        for i in ids:
            x,y=X[i],YY[i];Ki=null(np.vstack([(H@y).T,(x@H).T])%p,p)
            if len(Ki)!=d:break
            K.extend(Ki)
        if len(K)!=l*d or rank(np.array(K),p)!=l*d:continue
        for x,y in zip(X,YY):assert not np.any((x@H)@y%p)
        return X,YY,ids,b,h,T,attempt
    raise RuntimeError(('no finite witness',u,v,d,l,p))

def literal(X,Y,ids,u,v,d,p):
    E=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(E,p)==len(E)
    H=null(E,p).reshape(-1,v,u);K=[]
    for i in ids:
        Z=null(np.vstack([(H@Y[i]).T,(X[i]@H).T])%p,p);assert len(Z)==d;K.extend(Z)
    assert rank(np.array(K),p)==len(ids)*d

def scan():
    C=Counter();examples=[]
    for u in range(4,21):
      for v in range(u,101):
       S=u+v-2
       for d in range(u,S):
        r=u*v-S-d;lo=max(1,(r*d+S+d-1)//(S+d));hi=min((r+S+r*d-1)//(S+d+1),(r-1)//2,r-v)
        for t in range(lo,hi+1):
         n=r-t
         if not v<=n<=(u-1)*(v-1):continue
         assert (n*u*v+n+S-1)//(n+S)==r
         l=(n+t-1)//t+1;old=l<=u and (l-1)*d<=S;new=(l-1)*d<=S
         C['eligible']+=1;C['old_sharp_coordinate']+=old;C['new_sharp']+=new;C['new_not_old']+=new and not old
         if new and not old and len(examples)<10:examples.append((u,v,n,r,t,d,l))
    print('arithmetic',dict(C),'examples',examples,flush=True);return examples
if __name__=='__main__':
    examples=scan();cases=[]
    for u,d,l,h in [(4,4,5,4),(4,5,6,4),(4,8,7,2),(5,5,6,5),(5,7,8,3),(6,6,7,6),(6,11,9,2),(7,15,10,0),(8,13,9,8),(10,20,12,4),(6,9,8,-2)]:
        v=(l-1)*d+2-h;cases.append((u,v,d,l))
    for p in (10007,10009):
        rng=np.random.default_rng(20261206+p);C=Counter()
        for u,v,d,l in cases:
            X,Y,ids,b,h,T,a=witness(u,v,d,l,p,rng);C['constructive']+=1;C['anchors']+=l;C['incomplete_rows']+=b;C['finite_attempts']+=a
            if u*v<=200:literal(X,Y,ids,u,v,d,p);C['literal_matrix']+=1
            print('actual',p,(u,v,d,l),'incomplete',b,'recovered',h,'T',T,'rank',l*d,'attempt',a,flush=True)
        # These are independent random original grouped-equivalent residual systems, not the pole witness.
        for u,v,n,r,t,d,l in examples[:3]:
            X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
            a,b=grouped(n,u,v,X,Y,p);assert a==b==n*d;C['grouped_full']+=1
            print('grouped',p,(u,v,n),r,d,a,b,flush=True)
        print('total',p,dict(C),flush=True)

"""Exact finite-field audits for higher-degree recovery of conormal pole directions."""
from collections import Counter
from pathlib import Path
import sys
import numpy as np
prev=Path(__file__).resolve().parent.parent/'multidimensional-conormal-poles'
if not prev.exists():prev=Path('/mnt/data/friedland-multidimensional-poles')
sys.path.insert(0,str(prev))
from check import rank,null,inverse,ev,pp,shift,grouped

def solve(A,b,p):
    # Full row rank, solve using independent pivot columns.
    from check import elim
    R,I=elim(np.column_stack([A,b]).astype(np.int64),p)
    assert len(I)==len(A) and max(I)<A.shape[1]
    x=np.zeros(A.shape[1],np.int64);x[I]=R[:len(I),-1]
    assert np.array_equal(A@x%p,b%p)
    return x

def diagop(Y,a,p):
    u=Y.shape[1];B=np.vstack([Y,np.eye(u,dtype=np.int64)[0]]).T
    return (B@np.diag(np.r_[a,0])%p)@inverse(B,p)%p

def generate(u,v,d,l,p,rng):
    m=v-1; h=(l-1)*d-(v-2)
    assert l>u and 1<=h<=u-3 and l<=v-2
    I=list(range(1,l+1));ts=np.arange(l+1,dtype=np.int64)+1
    aux=np.arange(l+3,l+3+d,dtype=np.int64)
    E=np.array([ev(s,u,p) for s in aux]);y0=np.array([shift(pp(aux,u,p),j,u) for j in range(u-d)])
    Z=[];base=[];Cs=[];surv=[];assign=[]
    # Anchor bases at delta=0, and survivors of the zero-w equations.
    for i in I:
        k=i%l+1; root=pp([ts[i]],u,p)
        Y=np.array([pp([ts[i],ts[k]],u,p),root]+[shift(root,j,u) for j in range(2,u-1)])
        Zi=null((E@Y[0]%p)[None,:],p)@E%p;assert len(Zi)==d-1
        C=np.zeros((u,u),np.int64)
        if i==1:
            keep=np.eye(d-1,dtype=np.int64)
        elif i==2:
            j=next(j for j,z in enumerate(Zi) if z@base[0][0]%p)
            keep=np.eye(d-1,dtype=np.int64)[[j]]
        elif i<=h+2:
            deg=i # i=3,...,h+2 <=u-1
            j=next(j for j,z in enumerate(Zi) if z@Y[deg-1]%p)
            keep=np.eye(d-1,dtype=np.int64)[[j]]
            a=np.zeros(u-1,np.int64);a[deg-1]=1;C=diagop(Y,a,p)
        else:keep=np.zeros((0,d-1),np.int64)
        # Functionals on Zi whose common kernel is exactly keep.
        for L in null(keep,p):
            V=solve(np.vstack([Zi,ev(ts[i],u,p)]),np.r_[L,0],p)
            # y_i and V independent. Choose eigenvectors of A sending y_i to V.
            f=Y[0];B=[(V-f)%p,(V-2*f)%p]
            for row in Y:
                if rank(np.array(B+[row]),p)>len(B):B.append(row)
                if len(B)==u-1:break
            assert len(B)==u-1
            eig=np.r_[2,1,np.arange(3,u)]
            A=diagop(np.array(B),eig,p)
            assert np.array_equal(A@f%p,V)
            assign.append((i,np.array(B),eig))
        Z.append(Zi);base.append(Y);Cs.append(C);surv.append(keep@Zi%p)
    assert len(assign)==m-1-l
    # Exact limit: z-sum kernel and recovered w jet.
    zz=np.vstack(surv);ww=np.vstack([z@c%p for z,c in zip(surv,Cs)])
    assert len(zz)==d+h and rank(zz,p)==d
    assert rank(np.hstack([zz,ww]),p)==d+h
    # Test actual finite factors with nonzero delta, epsilon, eta.
    for attempt in range(1,13):
        delta,eps,eta=map(int,rng.integers(1,p,3))
        Yall=[y0];Aall=[np.zeros(u-d,np.int64)];tall=list(ts)
        for i,Y in zip(I,base):
            YY=Y.copy();YY[0]=(YY[0]+delta*YY[1])%p;Yall.append(YY)
            eig=np.zeros(u-1,np.int64)
            if 3<=i<=h+2:eig[i-1]=eta*(i-1)%p
            Aall.append(eig)
        for k,(i,Y,eig) in enumerate(assign,1):
            tnew=(ts[i]+eps*k)%p;tall.append(tnew)
            # Exact polynomial continuation: divide by X-t_i, multiply by X-tnew.
            YY=[]
            for y in Y:
                g=np.zeros(u-1,np.int64);g[-1]=y[-1]
                for j in range(u-2,0,-1):g[j-1]=(y[j]+ts[i]*g[j])%p
                assert np.array_equal(np.convolve(g,[-ts[i],1])%p,y)
                YY.append(np.convolve(g,[-tnew,1])%p)
            Yall.append(np.array(YY));Aall.append(eig)
        assert len(Yall)==m
        if len(set(tall[1:]))!=m-1:continue
        if any(ev(tall[k],u,p)@Yall[i][0]%p==0 for i in I for k in range(1,m) if k!=i):continue
        B0=np.vstack([y0,np.eye(u,dtype=np.int64)[:d]]).T
        D0=(B0@np.diag(np.r_[np.arange(1,u-d+1),np.zeros(d,dtype=np.int64)])%p)@inverse(B0,p)%p
        hd=u+d+m-1;H=np.zeros((hd,v,u),np.int64);H[:u,m]=np.eye(u,dtype=np.int64);H[:u,0]=-D0%p;H[u:u+d,0]=E
        X=[];Y=[];ids=[]
        for k,YY in enumerate(Yall):
            if k:
                D=diagop(YY,np.arange(1,u),p);A=diagop(YY,Aall[k],p)
                H[:,k]=(-H[:,m]@D-H[:,0]@A)%p;H[u+d+k-1,k]=ev(tall[k],u,p)
            for j,y in enumerate(YY):
                x=np.zeros(v,np.int64);x[k]=1;x[m]=j+1;x[0]=(x[0]+Aall[k][j])%p
                if k in I and j==0:ids.append(len(X))
                X.append(x);Y.append(y)
        X,Y=np.array(X),np.array(Y)
        assert len(X)==u*v-(u+v-2)-d
        K=[]
        for j in ids:
            x,y=X[j],Y[j];assert not np.any((x@H)@y%p)
            K0=null(np.vstack([(H@y).T,(x@H).T])%p,p)
            if len(K0)!=d:break
            K.extend(K0)
        if len(K)!=l*d or rank(np.array(K),p)!=l*d:continue
        for x,y in zip(X,Y):assert not np.any((x@H)@y%p)
        return X,Y,ids,attempt,h
    raise RuntimeError(('no finite witness',u,v,d,l,p))

def arithmetic():
    C=Counter();examples=[]
    for u in range(3,31):
      for v in range(u,151):
       S=u+v-2
       for d in range(2,u):
        r=(u-1)*(v-1)+1-d
        lo=max(1,(r*d+S+d-1)//(S+d));hi=min((r+S+r*d-1)//(S+d+1),(r-1)//2,r-v)
        for t in range(lo,hi+1):
         n=r-t
         if not v<=n<=(u-1)*(v-1):continue
         assert (n*u*v+n+S-1)//(n+S)==r
         l=(n+t-1)//t+1;b=(l-1)*d
         old=l<=u and b<=S or b<=v-2
         new=old or b<=S-3
         C['eligible']+=1;C['old_union']+=old;C['new_union']+=new;C['additional']+=new and not old
         if new and not old and u>=5 and len(examples)<8:examples.append((u,v,n,r,t,d,l))
    print('arithmetic',dict(C),'examples',examples,flush=True)
    return examples

if __name__=='__main__':
    examples=arithmetic()
    cases=[(4,10,2,5),(5,10,2,6),(5,18,3,7),(6,17,3,7),(6,24,4,7),(7,24,4,8),(8,37,5,9),(10,55,6,11)]
    # Generate valid new-bound cases by using the maximum recovery h=u-3.
    cases=[(u,(l-1)*d-(u-3)+2,d,l) for u,_,d,l in cases]
    for p in (10007,10009):
        rng=np.random.default_rng(20261206+p);C=Counter()
        for u,v,d,l in cases:
            X,Y,ids,a,h=generate(u,v,d,l,p,rng);C['cases']+=1;C['anchors']+=l;C['jet_directions']+=h;C['finite_attempts']+=a
            if u*v<=180:
                rad=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(rad,p)==len(rad)
                K=[]
                for j in ids:
                    R=np.vstack([rad,[np.outer(e,Y[j]).ravel() for e in np.eye(v,dtype=np.int64)],[np.outer(X[j],e).ravel() for e in np.eye(u,dtype=np.int64)]])
                    Z=null(R,p);assert len(Z)==d;K.extend(Z)
                assert rank(np.array(K),p)==l*d;C['literal_matrix_checks']+=1
            print('actual',p,(u,v,d,l),'recovered',h,'rank',l*d,'attempt',a,flush=True)
        for u,v,n,r,t,d,l in examples[:3]:
            X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
            a,b=grouped(n,u,v,X,Y,p);assert a==b==n*d;C['grouped_residual_full']+=1
            print('grouped',p,(u,v,n),r,a,b,flush=True)
        print('total',p,dict(C),flush=True)

"""Exact witnesses for recovery of every available polynomial direction."""
from pathlib import Path
import sys
old=Path(__file__).resolve().parent.parent/'sharp-multidimensional-poles'
if not old.exists():old=Path(__file__).resolve().parent.parent/'friedland-recovered-poles'
sys.path.insert(0,str(old))
from verify import *
from itertools import combinations

def sharp(u,v,d,l,p,rng,boundary=False):
    m=v-1; L=l-int(boundary);I=list(range(1,L+1))
    h=u-2 if boundary else (l-1)*d-(v-2)
    assert (boundary and v==u+2 and d==2 and l==u+1) or (l>u and l<=v-2 and 1<=h<=u)
    Hh=min(h,u-3); low=h-Hh
    degrees=list(range(3,3+Hh)); highs=[]
    if h>L-2:
        assert h==u and L==u+1 and d>=3 and Hh>=2
        highs.append(degrees[:2]);degrees=degrees[2:]
    highs += [[j] for j in degrees]
    hi={i+3:J for i,J in enumerate(highs)};lo=list(range(3+len(highs),3+len(highs)+low))
    assert 2+len(highs)+low<=L and (not low or highs)
    ts=np.arange(L+1,dtype=np.int64)+1;aux=np.arange(L+3,L+3+d,dtype=np.int64)
    E=np.array([ev(s,u,p) for s in aux]);y0=np.array([shift(pp(aux,u,p),j,u) for j in range(u-d)])
    Z=[];base=[];surv=[];assign=[];ci=[]
    for i in I:
        k=i%L+1;root=pp([ts[i]],u,p)
        Y=np.array([pp([ts[i],ts[k]],u,p),root]+[shift(root,j,u) for j in range(2,u-1)])
        Zi=null((E@Y[0]%p)[None,:],p)@E%p;assert len(Zi)==d-1
        if i==1:keep=np.eye(d-1,dtype=np.int64)
        elif i==2:
            j=next(j for j,z in enumerate(Zi) if z@base[0][0]%p);keep=np.eye(d-1,dtype=np.int64)[[j]]
        elif i in hi or i in lo:
            J=[j-1 for j in hi[i]] if i in hi else [1]
            V=Zi@Y[J].T%p
            ids=next(ids for ids in combinations(range(d-1),len(J)) if rank(V[list(ids)],p)==len(J))
            keep=np.eye(d-1,dtype=np.int64)[list(ids)]
        else:keep=np.zeros((0,d-1),np.int64)
        for Lf in null(keep,p):
            V=solve(np.vstack([Zi,ev(ts[i],u,p)]),np.r_[Lf,0],p)
            f=Y[0];B=[(V-f)%p,(V-2*f)%p]
            for row in Y:
                if rank(np.array(B+[row]),p)>len(B):B.append(row)
                if len(B)==u-1:break
            eig=np.r_[2,1,np.arange(3,u)];assert np.array_equal(diagop(np.array(B),eig,p)@f%p,V)
            assign.append((i,np.array(B),eig))
        Z.append(Zi);base.append(Y);surv.append(keep@Zi%p)
    assert len(assign)==m-1-L
    zz=np.vstack(surv);assert len(zz)==d+h and rank(zz,p)==d
    # Verify the exact combined first jet after normalized selected-pole elimination.
    for T in range(1,u+3):
        cc=[];W=[]
        for i,Y,Zi in zip(I,base,surv):
            k=i%L+1;c=np.zeros(u-1,np.int64)
            if i in lo:c[1]=1
            for j in hi.get(i,[]):c[j-1]=T
            C=diagop(Y,c,p);cc.append(c)
            ai=int(i in lo);ak=int(k in lo)
            w=(-Zi@C-((ak-ai)*(Zi@Y[1])*pow(int((ts[i]-ts[k])%p),-1,p)+ak*Zi[:,0])[:,None]*ev(ts[i],u,p))%p
            W.append(w)
        ww=np.vstack(W);J=np.hstack([zz,ww])
        if boundary:J=np.vstack([J,np.hstack([np.zeros((d,u),np.int64),E])])
        if rank(J,p)==len(J):break
    else:raise RuntimeError('first jet not injective')
    for attempt in range(1,13):
        delta,eps,eta=map(int,rng.integers(1,p,3));Yall=[y0];Aall=[np.zeros(u-d,np.int64)];tall=list(ts)
        for i,Y,c in zip(I,base,cc):
            YY=Y.copy();YY[0]=(YY[0]+delta*YY[1])%p;Yall.append(YY);Aall.append(eta*c*np.arange(u-1)%p)
        for k,(i,Y,eig) in enumerate(assign,1):
            tnew=(ts[i]+eps*k)%p;tall.append(tnew);YY=[]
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
                if (k in I or boundary and k==0) and j==0:ids.append(len(X))
                X.append(x);Y.append(y)
        X,Y=np.array(X),np.array(Y);assert len(X)==u*v-(u+v-2)-d
        K=[]
        for j in ids:
            x,y=X[j],Y[j];K0=null(np.vstack([(H@y).T,(x@H).T])%p,p)
            if len(K0)!=d:break
            K.extend(K0)
        if len(K)!=l*d or rank(np.array(K),p)!=l*d:continue
        for x,y in zip(X,Y):assert not np.any((x@H)@y%p)
        return X,Y,ids,h,T,attempt
    raise RuntimeError(('no finite witness',u,v,d,l,p))

def literal(X,Y,ids,u,v,d,p):
    rad=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)]);assert rank(rad,p)==len(rad)
    H=null(rad,p).reshape(-1,v,u);K=[]
    for j in ids:
        z=null(np.vstack([(H@Y[j]).T,(X[j]@H).T])%p,p);assert len(z)==d;K.extend(z)
    return rank(np.array(K),p)

def scan_sharp():
    C=Counter();ex=[]
    for u in range(3,31):
      for v in range(u,151):
       S=u+v-2
       for d in range(2,u):
        r=(u-1)*(v-1)+1-d
        lo=max(1,(r*d+S+d-1)//(S+d));hi=min((r+S+r*d-1)//(S+d+1),(r-1)//2,r-v)
        for t in range(lo,hi+1):
         n=r-t
         if not v<=n<=(u-1)*(v-1):continue
         l=(n+t-1)//t+1;b=(l-1)*d
         old=l<=u and b<=S or b<=v-2
         mid=old or b<=S-3
         new=mid or u>=4 and b<=S
         C['eligible']+=1;C['old_union']+=old;C['high_only']+=mid;C['sharp_union']+=new
         C['additional_vs_old']+=new and not old;C['additional_vs_high']+=new and not mid
         if new and not mid and u>=5 and len(ex)<8:ex.append((u,v,n,r,t,d,l))
    print('sharp arithmetic',dict(C),'examples',ex,flush=True);return ex

if __name__=='__main__':
    ex=scan_sharp()
    cases=[]
    for u,d,l,h in [(4,2,6,4),(5,2,7,5),(5,3,6,5),(6,3,7,6),(6,5,8,5),(7,2,9,7),(8,4,10,7),(10,6,11,10),(12,10,16,11),(6,2,9,5)]:
        v=(l-1)*d-h+2
        assert v>=l+2
        cases.append((u,v,d,l,False))
    cases += [(u,u+2,2,u+1,True) for u in (4,5,6,10,16)]
    for p in (10007,10009):
        rng=np.random.default_rng(20261207+p);C=Counter()
        for u,v,d,l,b in cases:
            X,Y,I,h,T,a=sharp(u,v,d,l,p,rng,b);C['cases']+=1;C['anchors']+=l;C['boundary']+=b;C['finite_attempts']+=a
            if u*v<=180:assert literal(X,Y,I,u,v,d,p)==l*d;C['literal_checks']+=1
            print('sharp',p,(u,v,d,l),'boundary',b,'jet',h,'T',T,'rank',l*d,'attempt',a,flush=True)
        # Unique exceptional u=4 construction not covered by the high/low allocation.
        u,v,d,l=4,10,3,5;r=u*v-u-v+2-d
        X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
        assert literal(X,Y,list(range(l)),u,v,d,p)==l*d;C['bounded_exception_full']+=1
        # Low-dimensional auxiliary negative control: no char-zero deficiency inference.
        u,v,d,l=3,5,2,4;r=u*v-u-v+2-d
        X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
        print('excluded auxiliary control',p,(u,v,d,l),literal(X,Y,list(range(l)),u,v,d,p),l*d,flush=True)
        for u,v,n,r,t,d,l in ex[:3]:
            X=rng.integers(0,p,(r,v),dtype=np.int64);Y=rng.integers(0,p,(r,u),dtype=np.int64)
            a,b=grouped(n,u,v,X,Y,p);assert a==b==n*d;C['grouped_full']+=1
            print('new grouped',p,(u,v,n),r,a,b,flush=True)
        print('sharp total',p,dict(C),flush=True)

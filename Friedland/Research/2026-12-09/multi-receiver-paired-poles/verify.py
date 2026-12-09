"""Exact fixed-integer checks of odd-own multi-receiver paired-row growth.
Depends on ../odd-own-double-pole/verify.py in the research repository.
Supply an alternative dependency path as argv[1]. No rank-dependent retries.
"""
import sys, importlib.util
from pathlib import Path
import numpy as np
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent.parent/'odd-own-double-pole'/'verify.py'
spec=importlib.util.spec_from_file_location('prior',path)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
arr,rr,ker,rank,grad,normals=v.arr,v.rr,v.ker,v.rank,v.grad,v.normals

def inv(A,p):
    h=len(A)
    R,piv=rr(np.c_[A,np.eye(h,dtype=np.int64)],p)
    assert piv==list(range(h))
    return R[:,h:]

def allocate(s,d,g):
    counts=np.zeros((s,g),dtype=np.int64)
    for i in range(g):
        for j in range(d):counts[(i*d+j)%s,i]+=1
    return counts

def test(t,d,a,b,k,n,g,s,p,shared=False,fixed=False):
    q=t//2;w=2 if t%2 else 1;E=b-q-(w-1);C=min(k,q,E//2);L=a+b-2;r=a*b-(t*L+d)//2
    assert a>=t+1 and b>=t+1 and s%w==0 and 1<=n<=k
    assert d>0 and (t*L+d)%2==0 and d<=L and d<=(t-2)*(a+b-2*t)
    assert r>=(n+g)*t+k+int(fixed) and d<=s*q
    if fixed==1:assert d<=a-2 and (w==1 or b>=t+2)
    if fixed==2:assert w==1 and s%2==0 and a>=t+2 and d<=2*(a-2)-(t if b==t+1 else 0)
    key=('alternating-multi-v1:' if fixed==2 else 'fixed-multi-v1:' if fixed else 'shared-multi-v1:' if shared else 'odd-multi-v1:')+':'.join(map(str,(t,d,a,b,k,n,g,s)))
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    receivers=np.arange(r-k,r);I=np.eye(2,dtype=np.int64)
    N=normals(y,z,t,d,n+g,p)
    x=arr(key+':mixed',(k,n+g,2));x[:,:n,:]=0
    for i in range(n):x[i,i]=[1,t+1]
    def evals(F,i,Y,Z):return np.concatenate([grad(F,Y[j],Z[j],x[l,i],p) for l,j in enumerate(receivers)],axis=0)
    oldrank=rank(np.concatenate([evals(F,i,y,z) for i,F in enumerate(N[:n])],axis=1),p)
    assert oldrank==n*d,('old',oldrank,n*d)
    counts=allocate(s,d,g)
    assert max(counts.sum(axis=1))<=k and max(counts.flat)<=q
    if w==2:assert max(counts.sum(axis=1))<=q
    if fixed:assert np.all(counts.sum(axis=1)+1<=E)
    elif shared:assert np.all(counts.sum(axis=1)+counts.max(axis=1)<=E)
    else:assert np.all(2*counts.sum(axis=1)<=E)
    Inew=np.eye(w,dtype=np.int64)
    Cnew=np.vstack([np.tile(e,(E,1)) for e in Inew]+([np.ones((1,2),np.int64)] if w==2 else []))
    tiles=[];leading=[]
    for tile in range(s//w):
        Z=arr(key+f':z{tile}',(len(Cnew),b));U=arr(key+f':u{tile}',(len(Cnew),a));vel=np.zeros_like(Z)
        defects=np.zeros(n+g,dtype=int)
        for row in range(w):
            j=0;Fcnt=int(counts[w*tile+row].max())
            if fixed:
                Fcnt=1;Z[row*E]=z[r-k-1-(tile%2 if fixed==2 else 0)]
            for i in range(g):
                h=int(counts[w*tile+row,i]);prev=0 if row==0 else int(counts[w*tile,i])
                for l in range(h):
                    if fixed:idx=row*E;private=row*E+1+j
                    elif shared:idx=row*E+l;private=row*E+Fcnt+j
                    else:idx=row*E+2*j;private=idx+1
                    Z[private]=z[(n+i)*t+prev+l]-Z[idx]
                    vel[private]=arr(key+f':v{tile}:{row}:{j}',(b,))
                    j+=1
                defects[n+i]+=h
        def matrix(i,Zcur,F):
            rows=[];R=[]
            for e in Inew:
                for xi,zi in zip(X,z[i*t:i*t+t]):
                    rows.append(np.einsum('i,j,k->ijk',e,xi,zi).ravel());R.append(np.zeros(d,np.int64))
            for c,u,zz in zip(Cnew,U,Zcur):
                for xi in I:
                    rows.append(np.einsum('i,j,k->ijk',c,xi,zz).ravel());R.append(-np.einsum('i,diab,a,b->d',xi,F,u,zz))
            return np.array(rows,np.int64)%p,np.array(R,np.int64)%p
        dirs=[];leads=[]
        for i,F in enumerate(N):
            T,R=matrix(i,Z,F);h=int(defects[i]);K,M=ker(T,p),ker(T.T,p)
            assert K.shape==M.shape==(2*w*b,h),('local',tile,i,K.shape,M.shape,h)
            if h:
                T1,_=matrix(i,Z+vel,F);D=M.T@((T1-T)%p)@K%p;assert rank(D,p)==h,('derivative',tile,i,h)
                W=K.reshape(w,2,b,h);W=np.concatenate([np.einsum('i,uibh,b->uh',x[l,i],W,z[j]) for l,j in enumerate(receivers)],axis=0)%p
                dirs.append(W)
                leads.append(W@inv(D,p)%p@M.T%p@R%p)
            elif i>=n:leads.append(np.zeros((w*k,d),np.int64))
        if dirs:assert rank(np.concatenate(dirs,axis=1),p)==sum(defects),('receiver',tile,defects.tolist())
        leading.append(np.concatenate(leads,axis=1));tiles.append((Z,U,vel))
    assert rank(np.concatenate(leading,axis=0),p)==g*d,('global pole',g*d)
    print('pole',t,d,a,b,k,n,g,s,p,'rank',g*d,'shared',shared,'fixed',fixed,flush=True)
    for tau in (1,2):
        Yall=[np.c_[y,np.zeros((r,s),np.int64)]];Zall=[z];Fnew=[np.concatenate([F,np.zeros((d,2,s,b),np.int64)],axis=2) for F in N]
        for tile,(Z,U,vel) in enumerate(tiles):
            Zcur=Z+tau*vel;YY=np.c_[U,np.zeros((len(Cnew),s),np.int64)];YY[:,a+w*tile:a+w*tile+w]=Cnew
            Yall.append(YY);Zall.append(Zcur)
            for i,F in enumerate(N):
                rows=[];R=[]
                for e in Inew:
                    for xi,zi in zip(X,z[i*t:i*t+t]):
                        rows.append(np.einsum('i,j,k->ijk',e,xi,zi).ravel());R.append(np.zeros(d,np.int64))
                for c,u,zz in zip(Cnew,U,Zcur):
                    for xi in I:
                        rows.append(np.einsum('i,j,k->ijk',c,xi,zz).ravel());R.append(-np.einsum('i,diab,a,b->d',xi,F,u,zz))
                R,piv=rr(np.c_[np.array(rows,np.int64),np.array(R,np.int64)],p);assert piv==list(range(2*w*b)),('extension solve',tile,i,tau)
                Fnew[i][:,:,a+w*tile:a+w*tile+w,:]=R[:,-d:].T.reshape(d,w,2,b).transpose(0,2,1,3)
        Yall=np.vstack(Yall);Zall=np.vstack(Zall);assert len(Yall)==len(Zall)==(a+s)*b-(t*(a+s+b-2)+d)//2
        for i,F in enumerate(Fnew):
            assert not np.any(np.einsum('diab,ja,jb->dji',F,Yall,Zall)%p)
            for xi,yi,zi in zip(X,Yall[i*t:i*t+t],Zall[i*t:i*t+t]):
                assert not np.any(np.einsum('i,diab,b->da',xi,F,zi)%p)
                assert not np.any(np.einsum('i,diab,a->db',xi,F,yi)%p)
        assert rank(np.concatenate([evals(F,i,Yall,Zall) for i,F in enumerate(Fnew)],axis=1),p)==(n+g)*d,('full extension',tau)
        print('extension',t,d,a,b,k,n,g,s,p,tau,'rank',(n+g)*d,flush=True)

CASES=[(3,3,7,4,2,1,2,6),(3,3,4,5,2,1,1,4),(5,3,6,7,2,1,1,2),(5,9,7,8,2,2,1,6),(5,8,8,8,2,2,2,8),(7,12,9,11,3,2,1,4),(7,10,11,13,3,3,2,8),(5,6,8,6,2,1,1,6)]
if __name__=='__main__':
    success=0
    for case in CASES:
        for p in (1009,1013):
            try:test(*case,p);success+=1
            except AssertionError as e:print('FIXTURE STOP',case,p,repr(e),flush=True)
    print('complete-disjoint',success,2*len(CASES))
    SCASES=[(7,4,12,8,3,1,3,4),(6,4,11,7,3,1,3,4),(6,8,9,9,4,1,2,4),(9,8,13,11,4,1,2,4)]
    success=0
    for case in SCASES:
        for p in (1009,1013):
            try:test(*case,p,shared=True);success+=1
            except AssertionError as e:print('FIXTURE STOP',case,p,repr(e),flush=True)
    print('complete-shared',success,2*len(SCASES))
    FCASES=[(6,6,13,7,3,3,1,2),(4,6,10,5,2,2,1,3),(7,9,12,9,3,3,1,4),(9,8,15,11,4,3,1,2),(5,5,10,7,2,2,2,6),(8,6,17,9,4,3,2,4)]
    success=0
    for case in FCASES:
        for p in (1009,1013):
            try:test(*case,p,fixed=True);success+=1
            except AssertionError as e:print('FIXTURE STOP',case,p,repr(e),flush=True)
    print('complete-fixed',success,2*len(FCASES))
    ACASES=[(4,8,8,5,2,1,1,4),(6,12,11,7,3,1,1,4),(8,16,15,9,4,2,1,4),(8,16,17,9,4,2,2,8)]
    success=0
    for case in ACASES:
        for p in (1009,1013):
            try:test(*case,p,fixed=2);success+=1
            except AssertionError as e:print('FIXTURE STOP',case,p,repr(e),flush=True)
    print('complete-alternating',success,2*len(ACASES))

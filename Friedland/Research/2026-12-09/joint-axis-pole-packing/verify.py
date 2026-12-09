"""Exact controls of same-target and two-target paired poles, both-axis growth.
Default dependency: ../odd-own-double-pole/verify.py; optional argv[1] path.
No rank-dependent factor sampling. Each profile uses identical integers at both primes.
"""
import sys, importlib.util
from pathlib import Path
import numpy as np

path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent.parent/'odd-own-double-pole'/'verify.py'
spec=importlib.util.spec_from_file_location('prior',path)
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
arr,rr,ker,rank,grad,normals=v.arr,v.rr,v.ker,v.rank,v.grad,v.normals


def test(t,d,a,b,alpha,beta,targets,p):
    """n=1 regular old plane, targets=1 or 2 new selected planes."""
    L=a+b-2;r=a*b-(t*L+d)//2;n=1+targets
    assert (t*L+d)%2==0 and t*n+1<=r
    assert d<=(t-2)*(a+b-2*t)
    if t%2:
        assert alpha%2==beta%2==0
        assert alpha+beta==(2*((d+1)//2) if targets==1 else 2*d)
    else:
        assert targets==1 and alpha+beta==d
    key=f'packed-poles-v1:{t}:{d}:{a}:{b}:{alpha}:{beta}:{targets}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    x0=np.array([1,t+1],np.int64);I=np.eye(2,dtype=np.int64)
    K=normals(y,z,t,d,n,p)
    assert rank(grad(K[0],y[-1],z[-1],x0,p),p)==d
    # Each record: (axis, offset, rows, probe coefficients, old tails, probes, velocity).
    tiles=[];all_y=[];all_z=[];pole_rows=[]
    for axis,count in ((0,alpha),(1,beta)):
        Y,Z=(y,z) if axis==0 else (z,y);A,B=Y.shape[1],Z.shape[1]
        w=2 if t%2 else 1;E=B-(t+w-1)//2
        C=np.vstack([np.tile(np.eye(w,dtype=np.int64)[j],(E,1)) for j in range(w)]+([np.ones((1,w),np.int64)] if w==2 else []))
        for offset in range(0,count,w):
            s=key+f':axis{axis}:offset{offset}'
            U=arr(s+':u',(len(C),A));V=arr(s+':v',(len(C),B));DV=np.zeros_like(V)
            for j in range(w):
                target=1 if targets==1 else j+1
                V[j*E+1]=Z[target*t]-V[j*E]
                DV[j*E+1]=arr(s+f':velocity{j}',(B,))
            def matrix(i,V0,F):
                F=F if axis==0 else F.transpose(0,1,3,2)
                rows=[];rhs=[]
                for e in np.eye(w,dtype=np.int64):
                    for x,zz in zip(X,Z[i*t:i*t+t]):
                        rows.append(np.einsum('i,j,k->ijk',e,x,zz).ravel());rhs.append(np.zeros(d,np.int64))
                for cc,uu,vv in zip(C,U,V0):
                    for x in I:
                        rows.append(np.einsum('i,j,k->ijk',cc,x,vv).ravel())
                        rhs.append(-np.einsum('i,diab,a,b->d',x,F,uu,vv))
                return np.array(rows,dtype=np.int64)%p,np.array(rhs,dtype=np.int64)%p
            blocks=[]
            for i,F in enumerate(K):
                T,R=matrix(i,V,F);T1,_=matrix(i,V+DV,F);size=2*w*B
                defect=0 if i==0 else (w if targets==1 else 1)
                N,M=ker(T,p),ker(T.T,p);assert N.shape==M.shape==(size,defect),(key,axis,offset,i,p,'kernel shape',N.shape,M.shape)
                if defect==0:continue
                D=M.T@((T1-T)%p)@N%p;assert rank(D,p)==defect,(key,axis,offset,i,p,'derivative')
                DI,piv=rr(np.c_[D,np.eye(defect,dtype=np.int64)],p);assert piv==list(range(defect))
                H=N@DI[:,defect:]%p@M.T%p@R%p
                W=np.einsum('i,wibd,b->wd',x0,H.reshape(w,2,B,d),Z[-1])%p
                blocks.append(W)
            pole_rows.append(np.concatenate(blocks,axis=1))
            tiles.append((axis,offset,w,C,U,V,DV))
    P=np.concatenate(pole_rows,axis=0);assert rank(P,p)==targets*d,(key,p,'combined pole')
    print('pole',t,d,a,b,alpha,beta,targets,p,'rank',targets*d,flush=True)
    for tau in (1,2):
        A,B=a+alpha,b+beta
        Yall=[np.c_[y,np.zeros((r,alpha),np.int64)]];Zall=[np.c_[z,np.zeros((r,beta),np.int64)]]
        Fnew=[np.zeros((d,2,A,B),np.int64) for _ in range(n)]
        for i,F in enumerate(K):Fnew[i][:,:,:a,:b]=F
        for axis,offset,w,C,U,V,DV in tiles:
            Y,Z=(y,z) if axis==0 else (z,y);aa,bb=Y.shape[1],Z.shape[1];count=alpha if axis==0 else beta;opp=beta if axis==0 else alpha
            V1=V+tau*DV;YY=np.c_[U,np.zeros((len(C),count),np.int64)];YY[:,aa+offset:aa+offset+w]=C
            ZZ=np.c_[V1,np.zeros((len(C),opp),np.int64)]
            Yall.append(YY if axis==0 else ZZ);Zall.append(ZZ if axis==0 else YY)
            for i,F in enumerate(K):
                F0=F if axis==0 else F.transpose(0,1,3,2)
                rows=[];rhs=[]
                for e in np.eye(w,dtype=np.int64):
                    for x,zz in zip(X,Z[i*t:i*t+t]):
                        rows.append(np.einsum('i,j,k->ijk',e,x,zz).ravel());rhs.append(np.zeros(d,np.int64))
                for cc,uu,vv in zip(C,U,V1):
                    for x in I:
                        rows.append(np.einsum('i,j,k->ijk',cc,x,vv).ravel());rhs.append(-np.einsum('i,diab,a,b->d',x,F0,uu,vv))
                T,R=np.array(rows,dtype=np.int64)%p,np.array(rhs,dtype=np.int64)%p
                H,piv=rr(np.c_[T,R],p);assert piv==list(range(2*w*bb)),(key,p,tau,axis,offset,i,'solve')
                H=H[:,-d:].T.reshape(d,w,2,bb).transpose(0,2,1,3)
                if axis==0:Fnew[i][:,:,a+offset:a+offset+w,:b]=H
                else:Fnew[i][:,:,:a,b+offset:b+offset+w]=H.transpose(0,1,3,2)
        # Actual corner radial labels. They kill the entire new-new sector.
        for i in range(alpha):
            for j in range(beta):
                Yall.append(np.eye(A,dtype=np.int64)[a+i:a+i+1]);Zall.append(np.eye(B,dtype=np.int64)[b+j:b+j+1])
        Yall=np.vstack(Yall);Zall=np.vstack(Zall)
        rnew=A*B-(t*(A+B-2)+d)//2;assert len(Yall)==len(Zall)==rnew
        # Every lifted basis vector obeys every actual radial and own long arm.
        for i,F in enumerate(Fnew):
            assert not np.any(np.einsum('diab,ja,jb->dji',F,Yall,Zall)%p)
            for x,yy,zz in zip(X,Yall[i*t:i*t+t],Zall[i*t:i*t+t]):
                assert not np.any(np.einsum('i,diab,b->da',x,F,zz)%p)
                assert not np.any(np.einsum('i,diab,a->db',x,F,yy)%p)
        assert rank(np.concatenate([grad(F,Yall[r-1],Zall[r-1],x0,p) for F in Fnew],axis=1),p)==n*d
        print('extension',t,d,a,b,alpha,beta,targets,p,tau,'rank',n*d,flush=True)


def arithmetic():
    for h in range(1,10001):
        a=96*h+7;d=64*h+3;t=a-2;k=32*h+2;m=2304*h*h+272*h+8;p=m//2
        L=a+m-2;D=L+m;r=p*t+k;T=m-a+1;q=36*h+1
        assert T-q*d==4*h-1 and q*d+1<=T
        assert 1+2*((m-a-1)//(2*d))==36*h+1
        assert k*(q+1)==p and k*q<p
        assert 2*a*m-t*L-2*r==d and 0<=r*D-a*m*m<D
        assert a<=m<=(a-1)*(m-1) and 1<=k<p
    print('infinite-family arithmetic',10000,flush=True)

if __name__=='__main__':
    cases=[(3,3,5,4,4,0,1),(3,3,5,4,2,2,1),(3,2,4,6,2,0,1),(5,7,7,6,4,4,1),(5,4,6,8,2,2,1),(7,9,9,8,4,6,1),(3,3,5,6,2,4,2),(4,4,5,6,1,3,1)]
    ok=0
    for case in cases:
        for p in (1009,1013):
            try:test(*case,p);ok+=1
            except AssertionError as e:print('FIXTURE STOP',case,p,repr(e),flush=True)
    print('completed profiles',ok,2*len(cases),flush=True)
    arithmetic()

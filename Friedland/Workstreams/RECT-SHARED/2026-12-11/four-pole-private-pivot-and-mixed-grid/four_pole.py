"""Compact published copy of executed exact actual d=0 checks."""
import numpy as np
from numba import njit
from scan import params,gate
from bridge_improved import ceil

@njit
def echelon(M,p,reduce=False):
    M=M.copy()%p; nr,nc=M.shape;k=0;piv=np.empty(min(nr,nc),dtype=np.int64)
    for j in range(nc):
        i=k
        while i<nr and M[i,j]==0:i+=1
        if i==nr:continue
        if i!=k:
            for l in range(nc):M[k,l],M[i,l]=M[i,l],M[k,l]
        x=1;y=0;a=M[k,j];b=p
        while b:q=a//b;a,b=b,a-q*b;x,y=y,x-q*y
        for l in range(j,nc):M[k,l]=M[k,l]*(x%p)%p
        for i in range(0 if reduce else k+1,nr):
            if i==k:continue
            z=M[i,j]
            if z:
                for l in range(j,nc):M[i,l]=(M[i,l]-z*M[k,l])%p
        piv[k]=j;k+=1
        if k==nr:break
    return M,piv[:k],k

def rank(M,p):return echelon(M,p)[2]
def inv(M,p):
    n=M.shape[0];R,piv,k=echelon(np.hstack((M,np.eye(n,dtype=np.int64))),p,True)
    assert np.array_equal(piv[:n],np.arange(n))
    return R[:,n:]
def mp(A,B,p):return A@B%p

def actual(b,c,p,check_full=True):
    r=ceil(3*b*c,b+c+1);d,f,h,H,j,J,sigma=params(b,c,r)
    good,D=gate(b,c,r);assert good and d==f==0
    rng=np.random.default_rng(202612110932+1009*b+101*c)
    x=np.arange(1,r+1,dtype=np.int64);poles=np.arange(r+1,r+5,dtype=np.int64)
    a=rng.integers(1,1000,(r,h+H),dtype=np.int64)%p
    be=rng.integers(1,1000,(r,j+J),dtype=np.int64)%p
    def ev(w,ss,left):
        arr=[];ofs=[]
        for i,s in enumerate(ss):
            ofs.append(len(arr))
            for e in range(-1,3*s+(1 if left else 0)):
                arr.append(w[:,i]*np.array([pow(int(z),e,p) for z in x],dtype=np.int64)%p)
        return np.array(arr).T,np.array(ofs)
    EL,lo=ev(a,[1]*h+[0]*H,True);ER,ro=ev(be,[1]*j+[0]*J,False)
    IL,IR=inv(EL,p),inv(ER,p)
    A=EL[:,lo[:h]+1];Q=ER[:,ro[:j]+1].T
    B=IR.T[:,np.concatenate((np.stack((ro[:j],ro[:j]+3),axis=1).ravel(),ro[j:]))]
    free=np.concatenate((lo[:h]+4,np.stack((lo[h:],lo[h:]+1),axis=1).ravel()))
    F=np.zeros((2*h+H,r),dtype=np.int64)
    F[2*np.arange(h),lo[:h]]=1;F[2*np.arange(h)+1,lo[:h]+3]=1
    F[2*h:,free]=rng.integers(1,1000,(H,len(free)),dtype=np.int64)%p
    P=mp(F,IL,p)
    assert not np.any(mp(P,A,p)) and not np.any(mp(P*x,A,p))
    assert not np.any(mp(Q,B,p)) and not np.any(mp(Q*x,B,p))
    assert rank(np.vstack((P,P*x)),p)==2*P.shape[0] and rank(np.vstack((Q,Q*x)),p)==2*j
    for e in (-1,2):
        xx=np.array([pow(int(z),e,p) for z in x],dtype=np.int64)
        L,R=mp(P*xx,A,p),mp(Q*xx,B,p)
        l0=np.zeros_like(L);r0=np.zeros_like(R)
        l0[2*np.arange(h)+(e==2),np.arange(h)]=1;r0[np.arange(j),2*np.arange(j)+(e==2)]=1
        assert np.array_equal(L,l0) and np.array_equal(R,r0)
    Ms=[];Ns=[];Ws=[];LR=[]
    for lam in poles:
        dd=np.array([pow(int(z-lam),-1,p) for z in x],dtype=np.int64)
        W=mp(IL,dd[:,None]*A%p,p)[free,:];Ws.append(W)
        L,R=mp(P*dd,A,p),mp(Q*dd,B,p);LR.append((L,R));Ms.append(L[2*h:]);Ns.append(R[:,2*j:])
    cap=rank(np.concatenate(Ws,axis=1),p);assert cap==4*h
    E=B[:,2*j:];assert rank(E,p)==J
    for i,l in [(0,0),(h//2,J//2),(h-1,J-1)]:
        X=np.zeros((h,2*j+J),dtype=np.int64);X[i,2*j+l]=1
        Y=sum(mp(mp(L,X,p),R.T,p) for L,R in LR)%p
        assert np.array_equal(Y[2*h:],sum(M[:,i,None]*N[None,:,l] for M,N in zip(Ms,Ns))%p)
        assert np.array_equal(np.sum(mp(A,X,p)*B,axis=1)%p,A[:,i]*E[:,l]%p)
    msg=f'{(b,c,r)} p={p} h,H,j,J={h,H,j,J} left={cap}/{4*h} D={D}'
    if check_full:
        T=sum(np.kron(M,N) for M,N in zip(Ms,Ns))%p
        tr=rank(T,p);assert tr>=H*j-D
        diag=(A[:,:,None]*E[:,None,:]).reshape(r,h*J)%p
        cr=rank(np.vstack((T,diag)),p);assert cr==h*J
        msg+=f' transfer={tr}/{H*j} combined={cr}/{h*J}'
    else:msg+=' (left and projection identities only; transfer rank not computed)'
    print(msg,flush=True)
if __name__=='__main__':
    for b,c in [(9,13),(23,34),(36,53),(73,108),(93,138),(153,224),(183,273)]:
        for p in (1009,1013):actual(b,c,p,check_full=b<100)

"""Compact replay of the executed residue construction; uses prior integer elimination.
Not a claim this packaged refactor has itself been executed.
Run python replay.py 0 105 1019; or 0 3 1031.
"""
import numpy as np
from pathlib import Path
import sys,csv
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'four-pole-private-pivot-and-mixed-grid'))
from four_pole import inv,rank
from scan import params
def actual(b,c,r,p,S=12):
    d,f,h,H,j,J,sigma=params(b,c,r);assert d==f and d in (0,1)
    ls=[d+1]*h+[d]*H;rs=[d+1]*j+[d]*J
    pp=r-b;q=r-c
    assert r==sum(3*s+2 for s in ls)==sum(3*t+1 for t in rs)
    rng=np.random.default_rng(202612110955+1009*b+101*c)
    x=np.arange(1,r+1,dtype=np.int64);poles=np.arange(r+1,r+S+1,dtype=np.int64);assert poles[-1]<p
    alpha=rng.integers(1,1000,(r,h+H),dtype=np.int64)%p
    beta=rng.integers(1,1000,(r,j+J),dtype=np.int64)%p
    def ev(w,ss,left):
        arr=[];ofs=[]
        for i,s in enumerate(ss):
            ofs.append(len(arr))
            for e in range(-1,3*s+(1 if left else 0)):
                arr.append(w[:,i]*np.array([pow(int(z),e,p) for z in x],dtype=np.int64)%p)
        return np.array(arr).T,np.array(ofs)
    EL,lo=ev(alpha,ls,True);ER,ro=ev(beta,rs,False)
    IL,IR=inv(EL,p),inv(ER,p)
    assert np.array_equal(IL@EL%p,np.eye(r,dtype=np.int64))
    assert np.array_equal(IR@ER%p,np.eye(r,dtype=np.int64))
    ast=np.cumsum([0]+ls[:-1]);pst=np.cumsum([0]+[s+1 for s in ls[:-1]])
    qst=np.cumsum([0]+rs[:-1]);bst=np.cumsum([0]+[t+1 for t in rs[:-1]])
    flat=lambda a:np.array([x for b in a for x in b],dtype=np.int64)
    A=EL[:,flat([[o+3*a+1 for a in range(s)] for o,s in zip(lo,ls)])]
    Q=ER[:,flat([[o+3*a+1 for a in range(t)] for o,t in zip(ro,rs)])].T
    B=IR.T[:,flat([[o+3*a for a in range(t+1)] for o,t in zip(ro,rs)])]
    F=np.zeros((pp,r),dtype=np.int64)
    F[np.arange(pp),flat([[o+3*a for a in range(s+1)] for o,s in zip(lo,ls)])]=1
    if d==0:
        free=np.concatenate((lo[:h]+4,np.stack((lo[h:],lo[h:]+1),axis=1).ravel()))
        F[2*h:,free]=rng.integers(1,1000,(H,len(free)),dtype=np.int64)%p
    else:F[:,lo+3*np.array(ls)+1]=rng.integers(1,1000,(pp,h+H),dtype=np.int64)%p
    P=F@IL%p
    assert not np.any(P@A%p) and not np.any((P*x)@A%p)
    assert not np.any(Q@B%p) and not np.any((Q*x)@B%p)
    assert rank(np.vstack((P,P*x)),p)==2*pp and rank(np.vstack((Q,Q*x)),p)==2*q
    for e in (-1,2):
        xx=np.array([pow(int(z),e,p) for z in x],dtype=np.int64)
        L=(P*xx)@A%p;R=(Q*xx)@B%p;l0=np.zeros_like(L);r0=np.zeros_like(R)
        for i,s in enumerate(ls):
            for a in range(s):l0[pst[i]+a+(e==2),ast[i]+a]=1
        for i,t in enumerate(rs):
            for a in range(t):r0[qst[i]+a,bst[i]+a+(e==2)]=1
        assert np.array_equal(L,l0) and np.array_equal(R,r0)
    T=np.zeros((H*j,h*J),np.int64)
    for lam in poles:
        dd=np.array([pow(int(z-lam),-1,p) for z in x],dtype=np.int64)
        L=(P*dd)@A%p;R=(Q*dd)@B%p
        co=np.array([(-1)**i*pow(int(lam),3*(d-i),p) for i in range(d+1)],dtype=np.int64)%p
        M=np.zeros((H,h),np.int64);N=np.zeros((j,J),np.int64)
        for i in range(d+1):
            assert np.array_equal(L[np.ix_(np.arange(pst[h],pp),ast[:h]+i)],L[np.ix_(np.arange(pst[h],pp),ast[:h])]*pow(int(lam),3*i,p)%p)
            assert np.array_equal(R[np.ix_(qst[:j]+i,np.arange(bst[j],2*c-r))],R[np.ix_(qst[:j],np.arange(bst[j],2*c-r))]*pow(int(lam),3*i,p)%p)
            M=(M+co[i]*L[np.ix_(pst[h:]+i,ast[:h])])%p
            N=(N+co[i]*R[np.ix_(qst[:j],bst[j:]+i)])%p
        T=(T+np.kron(M,N))%p
    Ed=np.zeros((r,J),np.int64)
    for a in range(d+1):
        co=np.array([(-1)**a*pow(int(z),3*(d-a),p) for z in x],dtype=np.int64)%p
        Ed=(Ed+co[:,None]*B[:,bst[j:]+a])%p
    diag=(alpha[:,:h,None]*Ed[:,None,:]).reshape(r,h*J)%p
    tr=rank(T,p);cr=rank(np.vstack((T,diag)),p)
    print((b,c,r),p,tr,cr,h*J,flush=True);assert cr==h*J
if __name__=='__main__':
    data=list(csv.DictReader((Path(__file__).parent/'ranks.csv').open()))
    start=int(sys.argv[1]) if len(sys.argv)>1 else 0
    end=int(sys.argv[2]) if len(sys.argv)>2 else len(data)
    p=int(sys.argv[3]) if len(sys.argv)>3 else 1019
    for row in data[start:end]:actual(int(row['b']),int(row['c']),int(row['r']),p)

"""Independent exceptional column test for pinned LOWER34 catalog. Exact F_1009.
Only HOT tests; no claims about col or pair tests. All random data deterministic.
"""
import numpy as np
import json
from collections import Counter
P=1009
CAT=[[15,18,95,6,0,2,5],[15,19,100,6,0,2,5],[16,17,95,6,0,2,5],[16,18,98,6,0,2,5],[16,18,99,6,0,2,5],[16,18,100,6,0,2,5],[16,18,101,6,0,2,5],[16,19,103,6,0,2,5],[16,19,105,6,0,2,5],[16,19,106,6,0,2,5],[16,20,107,6,0,2,5],[16,20,108,6,0,2,5],[16,20,109,6,0,2,5],[17,17,99,6,0,3,5],[17,17,100,6,0,2,5],[17,17,101,6,0,2,5],[17,18,103,6,0,2,5],[17,18,104,6,0,2,5],[22,24,181,7,0,2,7],[22,24,182,7,0,2,7],[22,25,186,7,0,2,7],[22,25,188,7,0,2,7],[22,26,192,7,0,2,7],[22,26,193,7,0,2,7],[23,23,180,7,0,2,7],[23,23,181,7,0,2,7],[23,23,183,7,0,2,7],[23,24,186,7,0,2,7],[23,25,190,7,0,2,7],[23,26,196,7,0,2,7],[23,27,200,7,0,2,7],[22,23,174,7,0,2,7]]

def rref(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    assert A.ndim==2
    r=0; piv=[]
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[r:,j])
        if not nz.size: continue
        t=r+int(nz[0]); A[[r,t]]=A[[t,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        coeff=A[:,j].copy(); coeff[r]=0
        A[:,j:]=(A[:,j:]-coeff[:,None]*A[r,j:])%P
        piv.append(j);r+=1
        if r==A.shape[0]:break
    return A,piv

def rank(A):return len(rref(A)[1])

def ker(A):
    R,piv=rref(A); n=R.shape[1]; free=[j for j in range(n) if j not in piv]
    B=np.zeros((len(free),n),dtype=np.int64)
    B[np.arange(len(free)),free]=1
    B[:,piv]=-R[:len(piv),free].T%P
    assert not np.any(np.asarray(A)@B.T%P)
    return B

def check(row,seed):
    a,b,E,k,flip,m,q=row
    if flip:a,b=b,a
    H=E+k-(b-m)*q
    Q=[(j+1)*H//m-j*H//m for j in range(m)]+[q]*(b-m)
    assert sum(Q)==E+k and sum(min(qj,k) for qj in Q)>=k*k and max(Q)<=a
    rng=np.random.default_rng(seed)
    F=[rng.integers(0,P,(qj,a),dtype=np.int64) for qj in Q]
    Y=rng.integers(0,P,(k,b),dtype=np.int64)
    if any(rank(f)!=qj for f,qj in zip(F,Q)) or rank(Y[:,:k])!=k:return
    if m==2 and (np.any(Y[:,:2]==0) or any((Y[i,0]*Y[j,1]-Y[i,1]*Y[j,0])%P==0 for i in range(k) for j in range(i))):return
    def V(i,y):return np.concatenate([f[:,i]*y[j]%P for j,f in enumerate(F)])
    C=np.array([V(i,Y[h]) for i in range(k) for h in range(k)])
    if rank(C)!=k*k:return
    N=ker(C); z=sum(Q[:m]); D=E+k-k*k
    assert N.shape==(D,E+k)
    diag=np.array([V(i,Y[i])[:z] for i in range(k)])
    priv=[]; dims=[]; full=[]; reduced=[]
    unit=np.eye(b,dtype=np.int64)
    expect=max(0,z-m-a-k+2)
    for i in range(k):
        Pi=ker(np.vstack([diag,[V(w,Y[i])[:z] for w in range(a)],[V(i,unit[j])[:z] for j in range(m)]]))
        dims.append(len(Pi))
        if len(Pi)!=expect:return
        X=np.array([V(w,Y[i]) for w in range(k,a)]+[V(i,unit[j]) for j in range(k,b)])
        W=X@N.T%P; priv.append(W)
        if m==2:
            reduced.extend(np.concatenate([W*Y[i,1]%P,-W*Y[i,0]%P],axis=1)%P)
        else:
            full.extend(np.kron(W,Pi)%P)
    n=k*(a+b-2*k)
    if m==2:
        S=ker(np.vstack([ker(F[0]),ker(F[1]),np.eye(a,dtype=np.int64)[:k]]))
        if len(S)!=expect:return
        rr=rank(reduced)
        if expect and rr!=n:return
        rr_full=rr*expect
        for i in range(k):
            Pi=ker(np.vstack([diag,[V(w,Y[i])[:z] for w in range(a)],[V(i,unit[j])[:z] for j in range(m)]]))
            h1=Pi[:,:Q[0]]@F[0]%P
            h2=Pi[:,Q[0]:]@F[1]%P
            assert not np.any((h1*Y[i,0]+h2*Y[i,1])%P)
            assert not np.any(h1[:,:k])
            assert rank(np.vstack([S,h1]))==expect
        return dict(row=row,Q=Q[:m],seed=seed,Pdim=expect,original_columns=n*expect,reduced_columns=n if expect else 0,reduced_rank=rr if expect else 0,original_rank=rr_full,original_ambient=D*z,reduced_ambient=2*D if expect else 0)
    A=np.asarray(full,dtype=np.int64)
    rr=rank(A) if len(full) else 0
    if rr!=n*expect:return
    return dict(row=row,Q=Q[:m],seed=seed,Pdim=expect,original_columns=n*expect,reduced_columns=None,reduced_rank=None,original_rank=rr,original_ambient=D*z,reduced_ambient=None)

if __name__=='__main__':
    results=[]
    for i,row in enumerate(CAT):
        for attempt in range(1,9):
            ans=check(row,15000+100*i+attempt)
            if ans is not None:break
        else:raise AssertionError(row)
        print(json.dumps(ans,separators=(',',':')),flush=True);results.append(ans)
    rs=[r for r in results if r['row'][5]==2]
    print(json.dumps(dict(status='PASS',cases=len(results),m2=len(rs),m3=len(results)-len(rs),m2_original_columns=sum(r['original_columns'] for r in rs),m2_reduced_columns=sum(r['reduced_columns'] for r in rs),m3_original_columns=sum(r['original_columns'] for r in results if r['row'][5]==3),original_columns=sum(r['original_columns'] for r in results),max_m2_original=max(r['original_columns'] for r in rs),max_m2_reduced=max(r['reduced_columns'] for r in rs),pdim_hist=dict(Counter(r['Pdim'] for r in rs))),sort_keys=True))

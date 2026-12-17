"""Exact Schur-like compression of a 4a cross block to 2a.
For invertible X_b and every y_b(t) nonzero, set
X_b f_{0v}=-diag(y_{b,1})g_v, X_b f_{1v}=diag(y_{b,0})g_v.
Then substitute in the c equations. Kernel dimension is preserved.
Fallback uses the original 4a block if conditions fail.
"""
from audit_cross import draws,rank,cross,P
import numpy as np
import time,sys,json,re,hashlib
from pathlib import Path
def inverse(M):
    a=len(M)
    A=np.concatenate((M,np.eye(a,dtype=np.int64)),axis=1)%P
    for c in range(a):
        ids=np.flatnonzero(A[c:,c])
        if not len(ids):return None
        j=c+int(ids[0]);A[[c,j]]=A[[j,c]]
        A[c]=A[c]*pow(int(A[c,c]),-1,P)%P
        f=A[:,c].copy();f[c]=0
        A=(A-f[:,None]*A[c][None,:])%P
    inv=A[:,a:]
    assert np.array_equal(M@inv%P,np.eye(a,dtype=np.int64))
    return inv
def half(a,x,y,z,b,c,inv):
    t=x[c]@inv%P
    b0=-t*y[b,:,1][None,:]%P
    b1=t*y[b,:,0][None,:]%P
    A=np.empty((2*a,2*a),dtype=np.int64)
    A[:a,:a]=b0*z[c,:,0,None]%P;A[:a,a:]=b0*z[c,:,1,None]%P
    A[a:,:a]=b1*z[c,:,0,None]%P;A[a:,a:]=b1*z[c,:,1,None]%P
    return A
def main():
    s=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(s).hexdigest()=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0"
    rows=[tuple(map(int,r)) for r in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩",s.decode().split("def table : Array Format := #[",1)[1].split("]\n",1)[0])]
    old=json.loads(Path(sys.argv[2]).read_text())
    start=time.monotonic();compressed=fallback=0;counts=[]
    for (a,m,q,h,k,n,r,seed),rec in zip(rows,old["cases"]):
        data=draws(seed,2*k*h+n*a*(a+2*(h+2)))[2*k*h:].reshape(n,a,-1)[np.arange(q)%n]
        x=data[:,:,:a]*(1+draws(173,q*a).reshape(q,a)%1008)[:,None,:]%P
        y=data[:,:,a:a+2];z=data[:,:,a+h+2:a+h+4]
        inv=[inverse(x[b]) if np.all(np.any(y[b]!=0,axis=1)) else None for b in range(q)]
        bad={(b,c):rr for b,c,rr in rec["deficient"]};count=0
        for b in range(q):
            for c in range(q):
                if b==c:continue
                if inv[b] is None:
                    rr=rank(cross(x,y,z,b,c));fallback+=1
                else:
                    rr=2*a+rank(half(a,x,y,z,b,c,inv[b]));compressed+=1;count+=1
                assert rr==bad.get((b,c),4*a),(a,m,b,c,rr)
        counts.append(dict(a=a,m=m,compressed=count,fallback=rec["checked"]-count))
    result=dict(seconds=time.monotonic()-start,compressed=compressed,fallback=fallback,all_ranks_match=True,cases=counts)
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k!="cases"})
if __name__=="__main__":main()

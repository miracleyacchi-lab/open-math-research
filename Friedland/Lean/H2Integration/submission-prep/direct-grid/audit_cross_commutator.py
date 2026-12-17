"""Compress cross blocks to a x a, using invertible head matrices
and two shears to avoid zero projective coordinates.

For b choose s with y0+s*y1 nonzero in each row; similarly t for c.
After an invertible change of the four unknown vectors, the equations are
g00=-A_b g10; g01=-A_b g11; g00=-B_c g01; g10=-B_c g11,
where A_b=X_b^{-1} diag(y1/(y0+s*y1)) X_b,
and B_c=X_c^{-1} diag(z1/(z0+t*z1)) X_c.
The original kernel is isomorphic to ker(A_b B_c-B_c A_b).
All computations are exact in F1009. Fallback is the full cross matrix.
"""
from audit_cross import draws,rank,cross,P
from audit_cross_half import inverse
import numpy as np
import time,sys,json,re,hashlib
from pathlib import Path
def slope_matrix(X,U,inv):
    if inv is None:return None
    for s in range(P):
        d=(U[:,0]+s*U[:,1])%P
        if np.all(d):
            t=np.array([int(u)*pow(int(v),-1,P)%P for u,v in zip(U[:,1],d)],dtype=np.int64)
            return inv@(t[:,None]*X)%P,s
    return None
def main():
    s=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(s).hexdigest()=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0"
    rows=[tuple(map(int,r)) for r in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩",s.decode().split("def table : Array Format := #[",1)[1].split("]\n",1)[0])]
    old=json.loads(Path(sys.argv[2]).read_text())
    assert len(rows)==len(old["cases"])==61
    start=time.monotonic();compressed=fallback=0;counts=[];max_s=0;nonzero_s=0
    for (a,m,q,h,k,n,r,seed),rec in zip(rows,old["cases"]):
        data=draws(seed,2*k*h+n*a*(a+2*(h+2)))[2*k*h:].reshape(n,a,-1)[np.arange(q)%n]
        x=data[:,:,:a]*(1+draws(173,q*a).reshape(q,a)%1008)[:,None,:]%P
        y=data[:,:,a:a+2];z=data[:,:,a+h+2:a+h+4]
        inv=[inverse(x[b]) for b in range(q)]
        A=[slope_matrix(x[b],y[b],inv[b]) for b in range(q)]
        B=[slope_matrix(x[b],z[b],inv[b]) for b in range(q)]
        for entry in A+B:
            if entry is not None:
                max_s=max(max_s,entry[1]);nonzero_s+=entry[1]!=0
        bad={(b,c):rr for b,c,rr in rec["deficient"]};count=0
        for b in range(q):
            for c in range(q):
                if b==c:continue
                if A[b] is None or B[c] is None:
                    rr=rank(cross(x,y,z,b,c));fallback+=1
                else:
                    L=A[b][0];M=B[c][0]
                    rr=3*a+rank((L@M-M@L)%P);compressed+=1;count+=1
                assert rr==bad.get((b,c),4*a),(a,m,b,c,rr)
        counts.append(dict(a=a,m=m,compressed=count,fallback=rec["checked"]-count))
    result=dict(seconds=time.monotonic()-start,compressed=compressed,fallback=fallback,max_shear=max_s,nonzero_shears=nonzero_s,all_ranks_match=True,cases=counts)
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k!="cases"})
if __name__=="__main__":main()

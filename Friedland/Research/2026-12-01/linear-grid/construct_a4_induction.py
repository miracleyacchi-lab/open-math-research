"""Deterministic 4×m×m integer-coordinate induction from a 4×3×3 seed.
Finite-field exact check in F101 (for tested m only); paper proof works over Q
using 1-variable polynomial root bound and exact rational ranks for all m.
"""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json
import numpy as np
src=Path(__file__).with_name('verify_a4_robust.py')
spec=spec_from_file_location('a4lib',src); lib=module_from_spec(spec);spec.loader.exec_module(lib)
P=101

X=np.array([[4,1,0,1],[2,4,2,0],[1,3,4,3],[4,0,4,0],[2,1,1,3]],dtype=np.int64)
Y=np.array([[1,2,1],[0,3,2],[3,3,4],[2,1,3],[4,4,4]],dtype=np.int64)
Z=np.array([[3,1,1],[0,0,1],[1,2,2],[3,4,4],[3,4,1]],dtype=np.int64)
assert lib.full_tangent(X,Y,Z)==36
assert lib.projected_normal(X,Y)==lib.projected_normal(X,Z)==2

def alpha(X,W):
    B=np.einsum('ti,tj->tij',X[:,2:],W).reshape(len(X),-1)%P
    return lib.normal(B).reshape(2,W.shape[1])

res=[]
for m in range(3,10):
    n=2*m-1
    assert X.shape==(n,4) and Y.shape==(n,m) and Z.shape==(n,m)
    assert lib.full_tangent(X,Y,Z)==4*m*m
    assert lib.projected_normal(X,Y)==lib.projected_normal(X,Z)==2
    rec=dict(m=m,r=n,rank=4*m*m,normal_rank=2,upper=int(max(X.max(),Y.max(),Z.max())))
    if m==9:
        res.append(rec);break
    AZ,AY=alpha(X,Z),alpha(X,Y)
    candidates=[(j,k) for j in range(m) for k in range(m)
                if (int(AZ[0,k])*int(AY[1,j])-int(AZ[1,k])*int(AY[0,j]))%P]
    assert candidates
    j,k=candidates[0]
    W1=np.pad(Y,((0,0),(0,1)))
    W2=np.pad(Z,((0,0),(0,1)))
    py=np.zeros(m+1,dtype=np.int64);py[m]=1
    pz=np.zeros(m+1,dtype=np.int64);pz[m]=1
    qy=py.copy();qy[j]+=1
    qz=pz.copy();qz[k]+=1
    Yn=np.vstack([W1,py,qy]); Zn=np.vstack([W2,pz,qz])
    Xzero=np.vstack([X,[1,0,0,0],[0,1,0,0]])
    rank_zero=lib.full_tangent(Xzero,Yn,Zn)
    assert rank_zero==4*(m+1)**2, (m,rank_zero)
    rec['epsilon_zero_full_rank']=rank_zero
    for e in range(1,4*(m+1)+2):
        px=np.array([1,0,e,0],dtype=np.int64)
        qx=np.array([0,1,0,e],dtype=np.int64)
        Xn=np.vstack([X,px,qx])
        if lib.full_tangent(Xn,Yn,Zn)==4*(m+1)**2:
            assert lib.projected_normal(Xn,Yn)==lib.projected_normal(Xn,Zn)==2
            break
    else: raise AssertionError((m,'no epsilon'))
    rec['j']=j;rec['k']=k;rec['epsilon']=e;rec['next_rank']=4*(m+1)**2
    res.append(rec)
    X,Y,Z=Xn,Yn,Zn
    print(rec,flush=True)
print('FINAL',res[-1])
print('A4_EXPLICIT_INTEGER_RECURSION_ACCEPTED')
Path(__file__).with_name('A4_RECURSION_RESULTS.json').write_text(json.dumps(res,indent=2))

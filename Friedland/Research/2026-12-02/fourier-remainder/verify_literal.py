"""Verify the untransformed Jacobian with actual roots of unity and factors.
C++ modular rank, no floating point. Build via: g++ -O3 -march=native rank_mod.cpp -o rank_mod
"""
import subprocess
import numpy as np
from pathlib import Path
from sympy import primitive_root,factorint
from verify_three_pool import params,etas

def run(p,ep,de):
    k,h,b=3,6,9;q,L,A,B,C,_=params(k,h,b,1);a,c=len(A),len(C);r=h*b;D=a+b+c
    root=pow(int(primitive_root(p)),(p-1)//r,p)
    assert (p-1)%r==0 and pow(root,r,p)==1 and all(pow(root,r//l,p)!=1 for l in factorint(r))
    e=etas(b,L+1,p);J=np.zeros((r*D,a*b*c),dtype=np.uint16)
    for t in range(r):
        x,y,z=[np.array([pow(root,t*u,p) for u in v],np.int64) for v in (A,B,C)]
        f=sum(pow(root,t*(l+1)*q,p)*e[l] for l in range(L))+de*pow(root,t,p)*e[-1]
        y=y*(1+ep*f)%p
        J[t*D:t*D+a]=np.einsum('il,j,k->lijk',np.eye(a,dtype=np.int64),y,z).reshape(a,-1)%p
        J[t*D+a:t*D+a+b]=np.einsum('i,jl,k->lijk',x,np.eye(b,dtype=np.int64),z).reshape(b,-1)%p
        J[t*D+a+b:(t+1)*D]=np.einsum('i,j,kl->lijk',x,y,np.eye(c,dtype=np.int64)).reshape(c,-1)%p
    rk=int(subprocess.run([str(Path(__file__).with_name('rank_mod').resolve()),str(p),str(J.shape[0]),str(J.shape[1])],input=J.astype('<u2',copy=False).tobytes(),stdout=subprocess.PIPE,check=True).stdout)
    print('LITERAL',a,b,c,'r',r,'p',p,'eps',ep,'delta',de,'rank',rk,'/',a*b*c,flush=True)
    return rk==a*b*c
if __name__=='__main__':
    for p in (109,163):
        assert any(run(p,ep,de) for ep,de in [(1,1),(2,3),(3,5),(5,7)]),p
    print('ALL_LITERAL_ACCEPTED',flush=True)

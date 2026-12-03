import numpy as np
from math import ceil
from itertools import permutations, combinations
from pathlib import Path
from collections import Counter
from math import gcd
from sympy import primitive_root, isprime

def rref(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p
    m,n=M.shape; h=0; piv=[]
    for j in range(n):
        nz=np.flatnonzero(M[h:,j]);
        if not len(nz): continue
        i=h+nz[0]
        if i!=h: M[[h,i]]=M[[i,h]]
        M[h]=M[h]*pow(int(M[h,j]),-1,p)%p
        v=M[:,j].copy();v[h]=0
        ix=np.flatnonzero(v)
        if len(ix):M[ix]=(M[ix]-v[ix,None]*M[h])%p
        piv.append(j);h+=1
        if h==m:break
    return M,piv

def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    n=M.shape[1]; R,P=rref(M,p);Q=[j for j in range(n) if j not in set(P)]
    N=np.zeros((n,len(Q)),dtype=np.int64)
    if Q:
        N[Q,np.arange(len(Q))]=1
        if P:N[P,:]=-R[:len(P),Q]%p
    assert np.all((M@N)%p==0)
    return N

def expected(a,b,c):return -(-a*b*c//(a+b+c-2))
def weights(a,b,c,r):
    g=gcd(a,r); A=a//g; R=r//g
    iv=pow(A,-1,R) if R>1 else 0
    counts=Counter(); G=[]
    for i in range(c):
        v=(iv*(i*R//c))%R
        G.append(v+R*counts[v]);counts[v]+=1
    return [i*r//a for i in range(a)],list(range(b)),G

def tp(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()

def chart_jac(F,sh,p):
    a,b,c=sh; D=a+b+c-2; N=a*b*c
    out=[]
    E=[np.eye(k,dtype=np.int64) for k in sh]
    for x,y,z in F:
        assert x[0]==y[0]==z[0]==1
        out.append(tp(x,y,z))
        out.extend(tp(u,y,z) for u in E[0][1:])
        out.extend(tp(x,u,z) for u in E[1][1:])
        out.extend(tp(x,y,u) for u in E[2][1:])
    return np.array(out,dtype=np.int64).T%p

def random_points(sh,r,p,rng):
    return [tuple(np.r_[1,rng.integers(0,p,size=k-1,dtype=np.int64)] for k in sh) for i in range(r)]

def fourier_points(sh,r,p):
    assert (p-1)%r==0
    root=pow(int(primitive_root(p)),(p-1)//r,p)
    return [tuple(np.array([pow(root,(l*(e-ex[0]))%r,p) for e in ex],dtype=np.int64) for ex in weights(*sh,r)) for l in range(r)]

def local_data(H,F,R,sh,p):
    a,b,c=sh; D=a+b+c-2; d=R.shape[1]; H=H.reshape(sh)
    # R = relation basis, with radial direction first per summand.
    Hess=[]; Cub=[]
    for i,(x,y,z) in enumerate(F):
        A=np.einsum('ijk,k->ij',H,z)%p
        B=np.einsum('ijk,j->ik',H,y)%p
        C=np.einsum('ijk,i->jk',H,x)%p
        T=np.zeros((D,D),dtype=np.int64)
        u=slice(1,a);v=slice(a,a+b-1);w=slice(a+b-1,D)
        T[u,v]=A[1:,1:]; T[v,u]=A[1:,1:].T
        T[u,w]=B[1:,1:]; T[w,u]=B[1:,1:].T
        T[v,w]=C[1:,1:]; T[w,v]=C[1:,1:].T
        Ri=R[i*D:(i+1)*D,:]
        Hess.append(T@Ri%p)
        # full tensor of cubic coefficients before symmetrization
        G=np.einsum('ijk,iu,jv,kw->uvw',H[1:,1:,1:],Ri[u],Ri[v],Ri[w],optimize=True)%p
        # p>3: symmetrized trilinear form is zero iff cubic is zero.
        Cub.append(sum(G.transpose(q) for q in permutations(range(3)))%p)
    return np.vstack(Hess),np.array(Cub)

def check_case(sh,r,p,F,tag):
    J=chart_jac(F,sh,p); K=null(J.T,p); R=null(J,p)
    N=J.shape[0]; sigma=J.shape[1]-N
    assert R.shape[1]==sigma+K.shape[1]
    if not K.shape[1]:return None
    HS=[];CS=[]
    for h in K.T:
        Q,G=local_data(h,F,R,sh,p); HS.append(Q);CS.append(G)
    # Common Hessian radical in relation space (all H), and kernel of map from H to all mixed cubic coefficients.
    Hrank=rank(np.column_stack([x.ravel() for x in HS]),p)
    Crank=rank(np.column_stack([x.ravel() for x in CS]),p)
    common=R.shape[1]-rank(np.vstack(HS),p)
    result=dict(tag=tag,shape=sh,r=r,p=p,sigma=sigma,defect=K.shape[1],relation_dim=R.shape[1],hessian_map_rank=Hrank,common_hessian_radical=common,cubic_map_rank=Crank)
    if K.shape[1]==1:
        result['hessian_restriction_rank']=rank(HS[0],p)
        result['cubic_nonzero']=bool(Crank)
    print(result,flush=True)
    return result

def main():
    rng=np.random.default_rng(20261202)
    # These are established exceptional formats: regression of necessary conditions,
    # not independent proofs of defect in characteristic zero.
    for sh in [(3,3,3),(3,5,5),(3,7,7)]:
      for p in [101,103]:
        r=expected(*sh);F=random_points(sh,r,p,rng)
        v=check_case(sh,r,p,F,'known_exception')
        assert v and v['defect']==1 and v['hessian_map_rank']==v['cubic_map_rank']==0
    # Deliberately singular finite-field samples; seek a one-dimensional annihilator
    # with Hessian or cubic certificate. This is a sufficient certificate via specialization.
    for sh in [(4,4,6),(5,8,9),(6,7,10),(4,4,4)]:
      r=expected(*sh);p=7 if r<15 else 11
      got=False
      for i in range(100):
        F=random_points(sh,r,p,rng);J=chart_jac(F,sh,p);defect=J.shape[0]-rank(J,p)
        if defect==1:
            v=check_case(sh,r,p,F,'singular_specialization')
            if v['hessian_restriction_rank'] or v['cubic_nonzero']:
                import json
                Path(__file__).with_name('certificate_'+'x'.join(map(str,sh))+'.json').write_text(json.dumps(dict(shape=sh,r=r,p=p,points=[[x.tolist() for x in t] for t in F],result=v),indent=2))
                got=True;break
      print('singular_search',sh,'success',got,'attempts',i+1,flush=True)
    import sys
    for sh in ([(5,8,9),(6,7,10),(4,4,4),(3,3,3)] if '--large' in sys.argv else [(5,8,9)]):
      r=expected(*sh);p=next(q for q in range(101,1000) if (q-1)%r==0 and isprime(q))
      check_case(sh,r,p,fourier_points(sh,r,p),'balanced_fourier')
if __name__=='__main__':main()

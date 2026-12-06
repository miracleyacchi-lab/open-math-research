import numpy as np
from itertools import product
from math import gcd,lcm
from scan import params,cd,prefix_cap
from mixed import mixed_cap,prefix_mixed
from verify import rank,null

def check(a,b,c,d,Q,F,p,seed):
    S,D,r,L,e,u,qmax,B=params(a,b,d);k=r-c;f=r-k*L
    assert sum(F)==f and Q+1<=qmax and cd(a*b*c,S+c)==r
    qs=[Q]*F[0]+[Q+1]*F[1];H=(d-e-Q*e,d-e-(Q+1)*e);V=((b-L-1)//L-Q,(b-L-1)//L-Q-1)
    hs=[H[0]]*F[0]+[H[1]]*F[1];w=k-f-sum(qs);assert w*e>=sum(hs)
    gd=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=mixed_cap(F,w,H,e,V,B);new=prefix_mixed(F,w,H,e,V,B)
    assert old>=gd>new
    assert all(prefix_cap(f,k-f*(q+1),d-e-q*e,e,(b-L-1)//L-q,B,3)>=gd for q in range(qmax+1))
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    K0=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert K0.shape[1]==D
    H3=K0.reshape(a,b,D);K=[]
    for i in range(r):
        A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
        N=null(A,p);assert N.shape[1]==d;K.append(N)
    src=[list(range(i*(L+1),(i+1)*(L+1))) for i in range(f)]
    start=f*(L+1);recv=[list(range(start+i*L,start+(i+1)*L)) for i in range(k-f)]
    assert start+(k-f)*L==r
    G=np.zeros((k,r),dtype=np.int64)
    for i,inds in enumerate(src):G[i,inds]=1
    for i,inds in enumerate(recv):G[f+i,inds]=1
    lambdas=[null(np.concatenate([K[i] for i in inds],axis=1).T,p).T for inds in recv]
    assert all(lam.shape==(e,D) for lam in lambdas)
    residues=[];pos=0;columns=np.cumsum([0]+hs)
    for s,inds in enumerate(src):
        U=null(np.concatenate([K[i] for i in inds],axis=1),p);assert U.shape[1]==d-e
        assert all(rank(np.concatenate([K[i] for i in inds if i!=omit],axis=1),p)==L*d for omit in inds)
        A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(inds)]
        E=[]
        for j in range(qs[s]):
            rec=pos+j;G[f+rec,inds[0]]=1;E.append(lambdas[rec]@A[0]%p)
        pos+=qs[s]
        T=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
        assert T.shape[1]==hs[s];residues.append([x@T%p for x in A])
    J=np.zeros((w*e,sum(hs)),dtype=np.int64)
    for j in range(w):
        rec=pos+j;lam=lambdas[rec]
        for s,inds in enumerate(src):
            coef=rng.integers(p,size=L+1,dtype=np.int64);G[f+rec,inds]=coef
            J[j*e:(j+1)*e,columns[s]:columns[s+1]]=sum(int(x)*(lam@A%p) for x,A in zip(coef,residues[s]))%p
    jr=rank(J,p);assert jr==sum(hs) and rank(G,p)==k
    U={};R={};npre=0
    for ff in product(*[range(max(0,x-1),x+1) for x in F]):
      dim=sum(x*y for x,y in zip(ff,H))
      ids=list(range(ff[0]*H[0]))+list(range(F[0]*H[0],F[0]*H[0]+ff[1]*H[1]))
      for ww in range(max(0,w-1),w+1):
        row=U.get((ff,ww-1));cols=[];corners=[]
        for i,x in enumerate(ff):
            smaller=tuple(y-(j==i) for j,y in enumerate(ff));cc=U.get((smaller,ww));cols.append(cc)
            corners.append(max(0,dim-H[i]-(ww-1)*e) if row is not None and cc is not None else None)
        U[ff,ww]=mixed_cap(ff,ww,H,e,V,B,cols,row,corners)
        R[ff,ww]=dim-rank(J[:ww*e,ids],p)
        assert R[ff,ww]<=U[ff,ww];npre+=1
        for i,cc in enumerate(cols):
            if cc is not None and row is not None:
                smaller=tuple(y-(j==i) for j,y in enumerate(ff))
                assert R[ff,ww]<=R[smaller,ww]+R[ff,ww-1]-R[smaller,ww-1]
    return (a,b,c,r),F,(Q,Q+1),H,w,e,old,new,gd,jr,npre

if __name__=='__main__':
    cases=[(12,26,183,15,0,(1,26)),(12,29,203,17,1,(1,24))]
    n=pre=0
    for p in (1009,1013):
      for i,(a,b,c,d,Q,F) in enumerate(cases):
        for j in range(5):
          try:res=check(a,b,c,d,Q,F,p,99001+100*i+j);break
          except AssertionError:
            if j==4:raise
        print('GF',p,res,'attempt',j+1,flush=True);n+=1;pre+=res[-1]
    print('ALL_MIXED_TRIANGULAR_CERTIFICATES',n,'PREFIX_RANKS',pre,flush=True)

from base import matrix_data,groups,exp,reduced,direct,null,rank,qraw
from scan import assignment,union_gain
import numpy as np

def check(sh,p):
    a,b,c=sh;r=exp(*sh);M=groups(r,c);G=np.repeat(np.arange(c),M);I=[np.flatnonzero(G==j) for j in range(c)]
    old,new,pi,targets,bounds=assignment(a,b,c,r);assert new==0,(sh,old,new)
    rng=np.random.default_rng(20261202+sum(sh)*100+p)
    for attempt in range(12):
        data=matrix_data(a,b,r,p,rng)
        if data is None:continue
        X,Y,V,U=data;P=[np.vstack([U[i] for i in ids]) for ids in I];W=[null(A,p) for A in P];L=[null(A.T,p).T for A in P]
        if all(w.shape[1]==max(0,qraw(a,b,r,m)) for w,m in zip(W,M)):break
    else:raise RuntimeError('nongeneric sample')
    Z0=np.eye(c,dtype=np.int64)[G];Z1=np.zeros_like(Z0);D=a*b-r;d0=sum(w.shape[1] for w in W)
    for g,h in pi.items():Z1[I[g],h]=np.arange(1,M[g]+1)
    # all target ranks independently, and complete projected derivative
    for h,gg in enumerate(targets):
        if gg:
            A=np.vstack([L[g]@np.vstack([Z1[i,h]*U[i] for i in I[g]])@W[h]%p for g in gg]);assert rank(A,p)>=bounds[h]
        else:assert bounds[h]==0
    P1=np.block([[L[g]@np.vstack([Z1[i,h]*U[i] for i in I[g]])@W[h]%p for h in range(c)] for g in range(c)])
    assert rank(P1,p)==d0
    for e in (1,2,3,4,5):
        Z=(Z0+e*Z1)%p;rr=rank(reduced(U,Z,p),p)
        if rr==c*D:break
    else:raise RuntimeError('no successful small epsilon')
    literal=a*b*c<=1000
    if literal:assert direct(X,Y,Z,p)==a*b*c
    print(dict(shape=sh,r=r,p=p,old_bound=old,new_bound=new,delta0=d0,projected_rank=rank(P1,p),reduced_rank=rr,epsilon=e,literal=literal,max_sources=max(map(len,targets))),flush=True)

if __name__=='__main__':
    cases=[(4,4,4),(4,7,8),(5,5,6),(5,7,10),(6,6,6),(6,7,12),(7,7,8),(8,8,11),(9,10,10),(10,10,12)]
    for sh in cases:
        for p in (1009,1013):check(sh,p)
    print('SUMMARY 20/20 global checks',flush=True)

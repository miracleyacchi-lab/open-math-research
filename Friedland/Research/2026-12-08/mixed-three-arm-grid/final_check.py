import numpy as np
from random import Random
from verify import mat,rank,f2
from itertools import product
# Recheck each rank shortfall in the initial sample, same fixed replacement seed.
failed=[(3,5,4,0,4),(2,3,2,0,2),(3,5,2,0,10),(4,4,4,4,0)]
for v in failed:
    got=[rank(mat(2,*v,1),p) for p in (1009,1013)]
    assert got==[f2(*v)]*2
    print('retry',v,got)
# Two rank oracles independent of random sampling: floor and ceil for every finite base.
for b,c in product(range(2,5),repeat=2):
    for s in sorted({b*c//3,(b*c+2)//3}):
        A=mat(3,b,c,b,c,s,1000+10*b+c)
        want=2*b*c+min(b*c,3*s)
        got=[rank(A,p) for p in (1009,1013)]
        assert got==[want,want],(b,c,s,got,want)
        print('3D base',b,c,s,got)
# Actual global full tangent matrix, all original point labels and all three arms.
def grid(a,P,Q,S,seed):
    rng=Random(seed);b=sum(P);c=sum(Q)
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64)
    rows=[];offp=0
    for i,p in enumerate(P):
      offq=0
      for j,q in enumerate(Q):
        for _ in range(S[i][j]):
          x=np.array([rng.randrange(1,101) for _ in range(a)]);y=np.zeros(b,dtype=np.int64);z=np.zeros(c,dtype=np.int64)
          y[offp:offp+p]=[rng.randrange(1,101) for _ in range(p)];z[offq:offq+q]=[rng.randrange(1,101) for _ in range(q)]
          rows.extend(np.einsum('i,j,k->ijk',u,y,z).ravel() for u in A)
          rows.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in B)
          rows.extend(np.einsum('i,j,k->ijk',x,y,w).ravel() for w in C)
        offq+=q
      offp+=p
    return np.asarray(rows,dtype=np.int64).T
for a,P,Q,S in [(4,[2,3],[2,3],[[2,2],[2,3]]),(4,[2,3],[3,3],[[2,2],[3,3]]),(5,[3,3],[3,3],[[3,3],[3,3]]),(5,[3,3],[3,4],[[3,4],[3,4]])]:
    M=grid(a,P,Q,S,20261208);target=a*sum(P)*sum(Q);r=sum(map(sum,S));den=a+sum(P)+sum(Q)-2
    assert r==(target+den-1)//den
    got=[rank(M,p) for p in (1009,1013)]
    assert got==[target,target],(a,P,Q,S,got)
    print('literal grid',a,sum(P),sum(Q),r,got)

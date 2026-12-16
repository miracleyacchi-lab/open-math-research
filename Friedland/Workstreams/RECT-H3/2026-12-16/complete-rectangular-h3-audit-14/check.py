import numpy as np
from itertools import product
P=1009
rng=np.random.default_rng(141216)
def rank(A):
    A=np.array(A,dtype=np.int64)%P
    if A.ndim!=2: raise ValueError(A.shape)
    h=0
    for j in range(A.shape[1]):
        cand=np.flatnonzero(A[h:,j])
        if not cand.size: continue
        v=h+cand[0]; A[[h,v]]=A[[v,h]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        A[h+1:,j:]=(A[h+1:,j:]-A[h+1:,j,None]*A[h,j:])%P
        h+=1
        if h==A.shape[0]: break
    return h

def system(F,X,k,Y=None):
    a,q=F.shape; n=len(X); s=a-k
    rows=[]
    for j in range(n):
        r=np.zeros((n,q),dtype=np.int64); r[j]=X[j]@F%P;rows.append(r.ravel())
    if Y is None:
        for i in range(k,a):
            for t in range(q):
                r=np.zeros((n,q),dtype=np.int64);r[:,t]=X[:,i];rows.append(r.ravel())
        for i in range(k): rows.append(np.outer(X[:,i],F[i]).ravel())
    else:
        for u in range(k):
            for i in range(k,a): rows.append(np.outer(X[:,i]*Y[:,u]%P,F[u]).ravel())
    return np.array(rows)

def witness(a,k,q,n,mode):
    s=a-k
    F=np.array([[pow(i+1,j,P) for j in range(q)] for i in range(a)],dtype=np.int64)
    if mode=='ordinary':
        X=np.zeros((n,a),dtype=np.int64)
        for j in range(min(n,s)): X[j,k+j]=1
        for j in range(s,n):
            X[j,0]=1
            for i in range(1+(j-s)*(q-1),min(a,1+(j-s+1)*(q-1))): X[j,i]=1
        return F,X,None
    X=np.array([[pow(i+1,j,P) for j in range(a)] for i in range(n)],dtype=np.int64)
    Y=np.zeros((n,k),dtype=np.int64);d=min(q-1,k)
    for j in range(n):
        for h in range(j*d,min((j+1)*d,k*s)): Y[j,h%k]=1
    return F,X,Y

def expected(a,k,q,n,mode):
    s=a-k
    return min(n*q,n+s*q+k-1) if mode=='ordinary' else n+min(n*min(q-1,k),k*s)

counts={};retries=0;gen_count=0
for a in range(3,10):
 for k in range(1,a):
  for q in range(1,a+1):
   for n in range(1,2*a+1):
    for mode in ['ordinary','selected']:
     F,X,Y=witness(a,k,q,n,mode)
     goal=expected(a,k,q,n,mode)
     for attempt in range(4):
      if mode=='selected' or attempt: F=rng.integers(0,P,(a,q),dtype=np.int64)
      got=rank(system(F,X,k,Y))
      if got==goal: break
     else: raise AssertionError((a,k,q,n,mode,got,goal))
     retries+=attempt
     counts[mode]=counts.get(mode,0)+1
     if (a+k+q+n)%5==0:
      for attempt in range(4):
       F=rng.integers(0,P,(a,q),dtype=np.int64); X=rng.integers(0,P,(n,a),dtype=np.int64)
       Y=None if mode=='ordinary' else rng.integers(0,P,(n,k),dtype=np.int64)
       got=rank(system(F,X,k,Y))
       if got==goal:break
      else: raise AssertionError(('random',a,k,q,n,mode,got,goal))
      gen_count+=1;retries+=attempt
print('constructed:',counts,'random:',gen_count,'extra attempts:',retries,'field:',P)

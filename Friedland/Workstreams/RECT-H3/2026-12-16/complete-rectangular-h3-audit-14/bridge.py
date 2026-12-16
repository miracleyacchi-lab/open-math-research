import numpy as np
from math import ceil
P=1009
rng=np.random.default_rng(20261216)
from pathlib import Path
exec(Path(__file__).with_name('check.py').read_text().split('counts={}')[0])
def bridge_witness(a,k,q,M):
    s=a-k; d=q-1; l=(a-1)%d; C=M-k; g=ceil(d/l) if l else C+1
    X=[]; Y=[]
    def add(x,js):
        y=np.zeros(M,dtype=np.int64); y[js]=1; X.append(x); Y.append(y)
    def vec(js):
        x=np.zeros(a,dtype=np.int64); x[js]=1; return x
    for j in range(k*s//d):
        add(rng.integers(1,P,a,dtype=np.int64),[i%k for i in range(j*d,(j+1)*d)])
    leftovers=[]
    for j in range(C):
        if l and j//g<C//g:
            lo=(j%g)*l; part=list(range(1+lo,1+min(d,lo+l)))
            residual=part+[i for i in range(1,a) if i not in part][:l-len(part)]
        else: residual=list(range(1,1+l))
        leftover=[i for i in range(1,a) if i not in residual]
        leftovers.append(residual)
        for i in range(k,a):add(vec([i]),[k+j])
        for t in range(0,len(leftover),d):add(vec([0]+leftover[t:t+d]),[k+j])
    for j in range(C//g):add(rng.integers(1,P,a,dtype=np.int64),list(range(k+j*g,k+(j+1)*g)))
    return np.array(X),np.array(Y),C//g

def matrix(F,X,Y,k):
    a,q=F.shape;n=len(X);M=Y.shape[1];rows=[]
    for j in range(n):
        r=np.zeros((n,q),dtype=np.int64);r[j]=X[j]@F%P;rows.append(r.ravel())
    for u in range(M):
        for i in range(k,a):
            v=X[:,i]*Y[:,u]%P
            if u<k:rows.append(np.outer(v,F[u]).ravel())
            else:
                for t in range(q):
                    r=np.zeros((n,q),dtype=np.int64);r[:,t]=v;rows.append(r.ravel())
        if u>=k:
            for i in range(k):rows.append(np.outer(X[:,i]*Y[:,u]%P,F[i]).ravel())
    return np.array(rows)
count=0; added=0; maxcols=0; retries=0
for a in range(4,11):
 for k in range(2,a):
  for q in range(3,min(a,k+1)+1):
   d=q-1;l=(a-1)%d
   if not l:continue
   g=ceil(d/l)
   for C in [g,g+1,2*g]:
    M=k+C
    X,Y,n=bridge_witness(a,k,q,M)
    for attempt in range(5):
        F=rng.integers(0,P,(a,q),dtype=np.int64)
        got=rank(matrix(F,X,Y,k))
        if got==len(X)*q:break
    else:raise AssertionError((a,k,q,M,got,len(X)*q))
    count+=1;added+=n;maxcols=max(maxcols,len(X)*q);retries+=attempt
print('bridge witnesses:',count,'extra products:',added,'max columns:',maxcols,'extra attempts:',retries)

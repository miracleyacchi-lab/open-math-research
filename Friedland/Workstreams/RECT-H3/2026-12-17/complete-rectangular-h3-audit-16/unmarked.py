import numpy as np
from check import rank,rng,P

def build(a,k,q,C,n):
    d=q-1;s=a-k;z,l=divmod(a-1,d);X=[];Y=[];pivot=0;labels=list(range(1,d+1));cursor=0
    def add(x,col):
        y=np.zeros(C,dtype=np.int64);y[col]=1;X.append(x);Y.append(y)
    def vec(I):
        x=np.zeros(a,dtype=np.int64);x[I]=1;return x
    for col in range(C):
        left=[labels[t%d] for t in range(cursor,cursor+l)];cursor+=l
        used=[i for i in range(1,a) if i not in left]
        for i in range(k,a):add(vec([i]),col)
        for j in range(z):add(vec([pivot]+used[j*d:(j+1)*d]),col)
    base=len(X);x=rng.integers(1,P,a,dtype=np.int64)
    for j in range(max(0,n-base)):
        X.append(x.copy());Y.append(np.array([pow(i+1,j,P) for i in range(C)],dtype=np.int64))
    return np.array(X[:n]),np.array(Y[:n])
def matrix(F,X,Y,k):
    a,q=F.shape;n=len(X);C=Y.shape[1];rows=[]
    for j in range(n):
        r=np.zeros((n,q),dtype=np.int64);r[j]=X[j]@F%P;rows.append(r.ravel())
    for u in range(C):
        for i in range(k,a):
            v=X[:,i]*Y[:,u]%P
            for t in range(q):
                r=np.zeros((n,q),dtype=np.int64);r[:,t]=v;rows.append(r.ravel())
        for i in range(k):rows.append(np.outer(X[:,i]*Y[:,u]%P,F[i]).ravel())
    return np.array(rows)%P
if __name__=='__main__':
    count=retries=0
    for a in range(2,8):
      for k in range(1,a+1):
       for q in range(2,a+1):
        for C in [1,3]:
         H=C*((a-k)*(q-1)+a-1);cap=H//(q-1)
         for n in [cap,cap+1]:
          for t in range(10):
           X,Y=build(a,k,q,C,n);F=rng.integers(0,P,(a,q),dtype=np.int64)
           if rank(matrix(F,X,Y,k))==min(n*q,n+H):break
          else:raise AssertionError((a,k,q,C,n))
          count+=1;retries+=t
    print('unmarked source exact ranks:',count,'extra attempts:',retries)

import numpy as np
P=1009
rng=np.random.default_rng(20261217)
def rank(A):
    A=A.copy()%P;r=0
    for j in range(A.shape[1]):
        if r==len(A):break
        ii=np.flatnonzero(A[r:,j])
        if not len(ii):continue
        i=r+int(ii[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%P;r+=1
    return r

def witness(a,k,q,C,n):
    d=q-1;s=a-k;M=k+C;u,v=divmod(k*s,d);z,l=divmod(a-1,d)
    X=[];Y=[]
    def add(x,cols):
        y=np.zeros(M,dtype=np.int64);y[cols]=1;X.append(x);Y.append(y)
    def vec(I):
        x=np.zeros(a,dtype=np.int64);x[I]=1;return x
    for j in range(u):add(rng.integers(1,P,a,dtype=np.int64),[t%k for t in range(j*d,(j+1)*d)])
    rem=[t%k for t in range(u*d,k*s)]
    labels=rem+[i for i in range(k) if i not in rem][:d-len(rem)]
    cursor=v;pivot=k
    for col in range(k,M):
        left=[labels[t%d] for t in range(cursor,cursor+l)];cursor+=l
        used=[i for i in range(a) if i!=pivot and i not in left]
        for i in range(k,a):add(vec([i]),[col])
        for j in range(z):add(vec([pivot]+used[j*d:(j+1)*d]),[col])
    base=len(X);x=rng.integers(1,P,a,dtype=np.int64)
    for j in range(max(0,n-base)):
        X.append(x.copy());Y.append(np.array([pow(i+1,j,P) for i in range(M)],dtype=np.int64))
    return np.array(X[:n]),np.array(Y[:n])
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
    return np.array(rows)%P
if __name__=='__main__':
    count=improved=retries=maxcols=0
    for a in range(3,9):
      for k in range(1,a):
       for q in range(2,k+2):
        d=q-1;s=a-k;l=(a-1)%d
        for C in [0,1,3,5]:
         H=k*s+C*(s*d+a-1);cap=H//d
         old=k*s//d+C*(s+(a-1)//d)+(C//((d+l-1)//l) if l else 0)
         improved+=cap>old
         for n in sorted(set([max(1,cap),cap+1,cap+2])):
          expected=min(n*q,n+H)
          for trial in range(10):
           X,Y=witness(a,k,q,C,n);F=rng.integers(0,P,(a,q),dtype=np.int64)
           got=rank(matrix(F,X,Y,k))
           if got==expected:break
          else:raise AssertionError((a,k,q,C,n,got,expected))
          count+=1;retries+=trial;maxcols=max(maxcols,n*q)
    print('rank witnesses:',count,'capacity improvements over audit14:',improved,'extra attempts:',retries,'max columns:',maxcols)
    found=[]
    for a in range(4,16):
     for b in range(a,40):
      L=a+b-2
      for c in range(b+1,(a-1)*(b-1)):
       r=(a*b*c+L+c-1)//(L+c);E=a*b-r;f=E-L
       if f<=0:continue
       for k in range(3,a):
        for M in range(k,b):
         B=b-M;s=a-k;C=M-k;q0=1+f//B;h=1+(f+B-1)//B;d=h-1
         if d>k or (k-q0)*d>a-1:continue
         l=(a-1)%d;old=k*s//d+C*(s+(a-1)//d)+(C//((d+l-1)//l) if l else 0)
         new=C*s+(k*s+C*(a-1))//d;need=a*M-(a+M-2)-k
         if old<need<=new:
          found.append((a,b,c,k,M,h,old,new,need))
          if len(found)>=5:break
        if len(found)>=5:break
       if len(found)>=5:break
      if len(found)>=5:break
     if len(found)>=5:break
    print('MARKED packing improvements (a,b,c,k,M,h,old,new,need):',found)

"""Direct three-arm matrix, independent reverse-column vectorized elimination."""
import random
import numpy as np

def rank(A,p):
    A=np.array(A,dtype=np.int64)[:,::-1].copy()%p
    k=0
    for j in range(A.shape[1]):
        ids=np.flatnonzero(A[k:,j]);
        if len(ids)==0:continue
        i=k+int(ids[0]); A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,None,j:])%p
        k+=1
        if k==len(A):break
    return k

def direct(m,t,E,p,seed):
    g=random.Random(seed);N=3*m*m;rr=[]
    for j in range(t+E):
        x=[g.randrange(1,p) for _ in range(3)];y=[g.randrange(1,p) for _ in range(m)];z=[g.randrange(1,p) for _ in range(m)]
        for i in range(3):rr.append([int(i==a)*y[b]*z[c] for a in range(3) for b in range(m) for c in range(m)])
        if j>=t:continue
        for i in range(m):rr.append([x[a]*int(i==b)*z[c] for a in range(3) for b in range(m) for c in range(m)])
        for i in range(m):rr.append([x[a]*y[b]*int(i==c) for a in range(3) for b in range(m) for c in range(m)])
    return rank(rr,p)

if __name__=='__main__':
    for m,t in [(7,8),(15,20),(16,21),(18,24)]:
        D=3*m*m-t*(2*m+1)
        for p in (1009,1013):
            E=(D+2)//3
            v=direct(m,t,E,p,17*m+p)
            print(m,t,E,p,v,3*m*m,flush=True)
            assert v==3*m*m

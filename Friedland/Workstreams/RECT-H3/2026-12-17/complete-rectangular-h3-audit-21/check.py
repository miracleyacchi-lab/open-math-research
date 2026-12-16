"""Audit 21 reproducible independent LOWER34 self and mixed conormal checks.
Equivalent to local check.py and mixed.py; both modes use the fixed catalog.
Run: python check.py ; python check.py mixed
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
P=1009
rng=np.random.default_rng(211217)
def null(A,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n).copy()%P
    piv=[]; h=0
    for j in range(n):
        ids=np.flatnonzero(A[h:,j])
        if not len(ids):continue
        i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=h]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[h,j:])%P
        piv.append(j);h+=1
        if h==len(A):break
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1; K[i,piv]=-A[:h,j]%P
    return K

def rank_panel(A,block=48):
    A=np.asarray(A,dtype=np.float64).copy()%P
    nr,nc=A.shape; h=0
    for left in range(0,nc,block):
        right=min(nc,left+block); start=h; piv=[]
        for j in range(left,right):
            ids=np.flatnonzero(A[h:,j])
            if not len(ids):continue
            i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
            if piv and right<nc:
                A[h,right:]=(A[h,right:]-A[h,piv]@A[start:h,right:])%P
            inv=pow(int(A[h,j]),-1,P)
            A[h,j:]=(A[h,j:]*inv)%P
            if h+1<nr and j+1<right:
                A[h+1:,j+1:right]=(A[h+1:,j+1:right]-A[h+1:,j,None]*A[h,j+1:right])%P
            piv.append(j);h+=1
            if h==nr:return h
        if piv and right<nc:
            A[h:,right:]=(A[h:,right:]-A[h:,piv]@A[start:h,right:])%P
    return h

def products(p,n,H,s):
    N=p*n-H-s
    X=rng.integers(0,P,(N,p),dtype=np.int64)
    Y=rng.integers(0,P,(N,n),dtype=np.int64)
    R=np.array([np.kron(x,y) for x,y in zip(X,Y)],dtype=np.int64)
    marks=np.zeros((s,p*n),dtype=np.int64)
    for i in range(s):marks[i,i*n+i]=1
    return X,Y,np.vstack((R,marks))

def direct(p,k,H):
    X,Y,R=products(p,k,H,k); N=len(X)
    F=null(R,p*k); assert len(F)==H
    z=max(0,H-p-k+2)
    ep=np.eye(p,dtype=np.int64); em=np.eye(k,dtype=np.int64)
    bases=[]
    for x,y in zip(X,Y):
        tangent=[np.kron(x,e) for e in em]+[np.kron(e,y) for e in ep]
        K=null(np.asarray(tangent)@F.T,H);assert len(K)==z
        bases.append(K)
    W=(np.stack(bases)@F)%P
    rows=[]
    for i in range(k,p):
        for u in range(k):
            weights=X[:,i]*Y[:,u]%P
            for coeff in [W[:,:,u*k:(u+1)*k],W[:,:,u::k]]:
                for j in range(coeff.shape[2]):
                    rows.append((weights[:,None]*coeff[:,:,j]).reshape(-1)%P)
    rank=rank_panel(rows);assert rank==N*z,(p,k,H,rank,N*z)
    return N,z,rank

CATALOG=[(13,5,34),(13,5,40),(13,5,33),(13,5,39),(13,5,28),(14,5,35),(14,5,43),(14,5,30),(14,5,40),(16,5,47),(17,5,49),(18,5,52),(19,5,54),(21,5,59),(22,5,62),(23,5,64),(24,5,67)]

def restrictions(p,m,G,t,delta,mixed):
    X,Y,R=products(p,m,G,t);F=null(R,p*m);assert len(F)==G
    ep=np.eye(p,dtype=np.int64);em=np.eye(m,dtype=np.int64)
    if delta:x,y=X[0],Y[0]
    else:x=rng.integers(0,P,p,dtype=np.int64)
    T0=[np.kron(x,e) for e in em]
    if delta:T0 += [np.kron(e,y) for e in ep]
    count=0
    pairs=((h,l) for h in range(p+1) for l in range(max(0,h-p+t),min(h,t)+1)) if mixed else ((h,h) for h in range(t+1))
    for h,l in pairs:
        I=list(range(l))+list(range(t,t+h-l));T=T0[:]
        for i in I:
            T += [np.kron(ep[i],e) for e in em]
            if i<t:T += [np.kron(e,em[i]) for e in ep]
        expected=max(0,max(0,p-h-1)*max(0,m-l-delta)-(p*m-G-l-delta))
        got=len(null(np.array(T)@F.T,G));assert got==expected,(p,m,G,t,delta,h,l,got,expected)
        count+=1
    return count

if __name__=='__main__':
    import sys
    mixed=len(sys.argv)>1 and sys.argv[1]=='mixed'
    if not mixed:
        for rows,cols in [(5,7),(61,83),(83,61),(111,130),(130,111)]:
            for rr in [1,min(rows,cols)//2,min(rows,cols)]:
                A=rng.integers(0,P,(rows,rr))@rng.integers(0,P,(rr,cols))%P
                A[:,0]=0
                assert rank_panel(A)==cols-len(null(A,cols))
        print('PASS panel cross-check 15 matrices')
    count=0;attempts=0
    for p in range(2,8):
        for m in range(2,8):
            for t in range(min(p,m)+1):
                for G in sorted({1,max(1,p*m-t-1),max(1,(p*m-t)//2)}):
                    if p*m-G-t<1:continue
                    for delta in (0,1):
                        for trial in range(3):
                            try:count+=restrictions(p,m,G,t,delta,mixed);attempts+=trial;break
                            except AssertionError:
                                if trial==2:raise
    print('PASS restriction dimensions',count,'additional attempts',attempts,flush=True)
    if not mixed:
        total=0
        for p,k,H in CATALOG:
            for trial in range(1,4):
                try:
                    N,z,rank=direct(p,k,H);total+=rank
                    print(p,k,H,N,z,rank,'attempt',trial,flush=True);break
                except AssertionError:
                    if trial==3:raise
        print('PASS direct self',len(CATALOG),'columns',total)
    assert all(H<=3*(p+k-4) for p,k,H in CATALOG)

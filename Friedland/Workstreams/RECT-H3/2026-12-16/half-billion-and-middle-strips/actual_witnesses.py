from baseline_sieve import classify
from block import exact_rank_block

P=1009
import math,json
import numpy as np
def echelon(A):
    A=A.copy()
    k=0
    piv=[]
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[k:,j])
        if not nz.size: continue
        i=k+int(nz[0])
        A[[k,i]]=A[[i,k]]
        A[k,j:]=(A[k,j:]*pow(int(A[k,j]),P-2,P))%P
        rows=A[k+1:,j].nonzero()[0]+k+1
        for ii in range(0,len(rows),128):
            rr=rows[ii:ii+128]
            if len(rr): A[rr,j:]=(A[rr,j:]-A[rr,j,None]*A[k,None,j:])%P
        piv.append(j)
        k+=1
        if k==A.shape[0]:break
    return A,piv
def null(A):
    A,piv=echelon(A)
    cols=A.shape[1]; free=[i for i in range(cols) if i not in set(piv)]
    X=np.zeros((cols,len(free)),dtype=np.int64)
    X[free]=np.eye(len(free),dtype=np.int64)
    for j,p in reversed(list(enumerate(piv))):
        X[p]=(-A[j,p+1:] @ X[p+1:])%P
    return X
def cert(a,b,c,seed):
    L,R,E,g=classify(a,b,c)
    rng=np.random.Generator(np.random.PCG64(seed))
    X=rng.integers(0,P,size=(R,a),dtype=np.int64)
    Y=rng.integers(0,P,size=(R,b),dtype=np.int64)
    ZZ=rng.integers(0,P,size=(R-c,c),dtype=np.int64)
    N=null((X[:,:,None]*Y[:,None,:]).reshape(R,a*b))
    if N.shape[1]!=E:return False,0,0
    W=N.reshape(a,b,E)
    C=[np.concatenate((np.einsum('ijk,j->ik',W,Y[i]),np.einsum('ijk,i->jk',W,X[i])),axis=0)%P for i in range(R)]
    Ks=[null(C[i]) for i in range(c)]
    G=np.concatenate([np.concatenate([((C[j]@Ks[i])*ZZ[j-c,i])%P for i in range(c)],axis=1) for j in range(c,R)],axis=0)
    found=exact_rank_block(G)
    return found==G.shape[1],found,G.shape[1]
def main():
    totals={}
    for a in [5,6]:
        formats=[]
        for b in range(a,(35 if a==5 else 24)):
            for c in range(b+1,(a-1)*(b-1)+1):
                if not classify(a,b,c)[3]:
                    formats.append((a,b,c))
        verified=0
        for dims in formats:
            a,b,c=dims
            ss=7400000+100000*a+100*b+c
            for step in range(4):
                ok,rank,need=cert(a,b,c,ss+step)
                if ok:
                    print(json.dumps([a,b,c,ss+step,rank,need]),flush=True); verified+=1;break
            else:
                print(json.dumps({"failed":dims,"rank":rank,"cols":need}),flush=True)
        totals[a]={"candidates":len(formats),"passed":verified}
    print(json.dumps(totals,sort_keys=True),flush=True)
if __name__=="__main__": main()

# Exact genuine quotient and normalized projected derivative test (finite field).
import numpy as np
from literal import rank_reduce,P
def kernel(A):
    a=np.asarray(A,dtype=np.int64)
    r,red,piv=rank_reduce(a,True)
    free=sorted(set(range(a.shape[1]))-set(piv))
    N=np.zeros((a.shape[1],len(free)),dtype=np.int64)
    N[free,np.arange(len(free))]=1
    N[piv,:]=-red[:r,free]%P
    assert not ((a@N)%P).any()
    return N
def quotient(B,M,rng):
    Y=rng.integers(P,size=(M,B),dtype=np.int64)
    t=np.arange(1,M+1)
    Q=kernel(np.concatenate((Y,t[:,None]*Y%P),axis=1))
    assert Q.shape==(2*B,2*B-M)
    return Q[:B].T,Q[B:].T
def run(B,Mh,Mg,full,l,seed):
    K=2*B-Mg;D=Mh-B
    f=sum(2*B-z-2 for z in full);dr=D-f
    assert dr>=0 and K>=2
    rng=np.random.default_rng(seed)
    P1,P2=quotient(B,Mg,rng)
    fq=[quotient(B,M,rng) for M in full]
    Y=rng.integers(P,size=(B,Mh),dtype=np.int64)
    W=kernel(Y);assert W.shape==(Mh,D)
    t=np.arange(1,Mh+1)
    V=rng.integers(P,size=(Mh,2),dtype=np.int64)
    Z=rng.integers(P,size=(Mh,l),dtype=np.int64)
    rows=[]
    # Completed t^2 divided differences (the missing term is ordinary A row)
    Qm=(Y@(t[:,None]*W)%P)
    for i in range(Mh):
        chunks=[]
        for p1,p2 in fq:
            ords=np.stack((p1@Y[:,i]%P,p2@Y[:,i]%P))
            U=kernel(ords)
            if U.shape!=(p1.shape[0],p1.shape[0]-2):return None
            chunks.append((Qm.T@p1.T@U)%P)
        H=np.concatenate(chunks,axis=1) if chunks else np.zeros((D,0),dtype=np.int64)
        J=kernel(H.T)
        if J.shape!=(D,dr):return None
        ordinary=[P1@Y[:,i]%P,P2@Y[:,i]%P]
        rows.extend(np.outer(o,Z[i]).ravel()%P for o in ordinary)
        coeff=np.zeros((Mh,2),dtype=np.int64)
        for j in range(Mh):
            if i!=j:coeff[j]=(V[j]-V[i])*pow(int((t[j]-t[i])%P),-1,P)%P
        base=(P1@(Y@(coeff[:,0,None]*W%P)%P)+P2@(Y@(coeff[:,1,None]*W%P)%P))%P
        proj=base@J%P
        rows.extend(np.outer(v,Z[i]).ravel()%P for v in proj.T)
    rank=rank_reduce(rows)[0];expect=min(Mh*min(dr+2,K),K*l)
    if rank!=expect:return None
    return (len(full),'d0' if dr==0 else ('clipped' if dr+2>=K else 'partial'),'over' if Mh*min(dr+2,K)>=K*l else 'under')
if __name__=='__main__':
    from collections import Counter
    co=Counter();retries=0
    for B in (4,5,6,8,10,13,17,21):
        for m in range(B,2*B-2):
            for Mh,Mg in ((m,m+1),(m+1,m),(m+1,m+1)):
                D=Mh-B
                for w in (1,2,3):
                    # mixed full counts, and high-only.
                    for full in {tuple(m+i%2 for i in range(w)),(m+1,)*w}:
                        if sum(2*B-t-2 for t in full)>D:continue
                        for l in (1,3,Mh//2,Mh,Mh+2):
                            tag=None
                            for attempt in range(10):
                                tag=run(B,Mh,Mg,full,l,20261215+B+Mh*7+Mg*11+w*13+l*17+10007*attempt)
                                if tag is not None:break
                                retries+=1
                            assert tag is not None,(B,Mh,Mg,full,l)
                            co[tag]+=1
    print('genuine full-normalized partial ranks',sum(co.values()))
    for k,v in sorted(co.items()):print(k,v)
    print('discarded nongeneric modular specializations',retries)
    print('PASS')

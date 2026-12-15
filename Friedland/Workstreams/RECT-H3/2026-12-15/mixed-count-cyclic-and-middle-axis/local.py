# Actual unequal-source derivative rows with genuine quotient from target radial products.
import numpy as np
from literal import rank_reduce,P
def kernel(A):
    rank,C,piv=rank_reduce(A,True)
    free=sorted(set(range(A.shape[1]))-set(piv))
    N=np.zeros((A.shape[1],len(free)),dtype=np.int64)
    N[free,np.arange(len(free))]=1
    N[piv,:]=-C[:rank,free]%P
    assert not ((A@N)%P).any()
    return N
def run(B,Mh,Mg,l,seed):
    K=2*B-Mg;D=Mh-B;d=D+2
    assert B>=K+D-1 and K>=2 and d>=2
    rng=np.random.default_rng(seed)
    # Genuine target quotient map, from its own radial constraints; two P maps.
    Yg=rng.integers(P,size=(Mg,B),dtype=np.int64)
    tg=np.arange(1,Mg+1)
    A=np.concatenate((Yg,tg[:,None]*Yg%P),axis=1)
    Q=kernel(A);assert Q.shape==(2*B,K)
    P1,P2=Q[:B].T,Q[B:].T
    Y=rng.integers(P,size=(B,Mh),dtype=np.int64)
    W=kernel(Y);assert W.shape==(Mh,D)
    t=np.arange(1,Mh+1)
    V=rng.integers(P,size=(Mh,2),dtype=np.int64)
    Z=rng.integers(P,size=(Mh,l),dtype=np.int64)
    rows=[]
    for i in range(Mh):
        ord1=P1@Y[:,i]%P;ord2=P2@Y[:,i]%P
        rows.extend((np.outer(ord1,Z[i]).ravel()%P,np.outer(ord2,Z[i]).ravel()%P))
        for Wj in W.T:
            diff=np.zeros((Mh,2),dtype=np.int64)
            for j in range(Mh):
                if i!=j:diff[j]=(V[j]-V[i])*pow(int((t[j]-t[i])%P),-1,P)%P
            coeff=(Wj[:,None]*diff)%P
            p=((P1@(Y@coeff[:,0]%P))+(P2@(Y@coeff[:,1]%P)))%P
            rows.append(np.outer(p,Z[i]).ravel()%P)
    actual=rank_reduce(rows)[0];expect=min(Mh*min(d,K),K*l)
    assert actual==expect,(B,Mh,Mg,l,actual,expect)
    return ('square' if K==B else 'nonsquare', 'under' if Mh*d<K*l else 'over', 'l>=M' if l>=Mh else 'l<M', 'clipped' if d>K else ('D0' if D==0 else 'Dplus'))
if __name__=='__main__':
    from collections import Counter
    co=Counter()
    for B in (4,5,6,8,10,13,17,21):
        for M in (B,B+1,B+2,B+4,B+6):
            for Mh,Mg in ((M,M+1),(M+1,M),(M+1,M+1)):
                if Mh-B+2<2 or 2*B-Mg<2:continue
                for l in (1,2,3,Mh//2,Mh-1,Mh,Mh+2):
                    co[run(B,Mh,Mg,l,20261215+B+2*Mh+3*Mg+4*l)]+=1
    print('local actual divided-difference/ordinary ranks',sum(co.values()))
    for k,v in sorted(co.items()):print(k,v)
    print('PASS')

import numpy as np
from packet_bound import arith,extra
P=1009

def echelon(A, reduced=False):
    A=np.array(A,dtype=np.int64,copy=True)%P
    n,m=A.shape; piv=[];j=0
    for k in range(m):
        hits=np.flatnonzero(A[j:,k])
        if not len(hits):continue
        i=j+int(hits[0]); A[[i,j]]=A[[j,i]]
        A[j,k:]=A[j,k:]*pow(int(A[j,k]),-1,P)%P
        start=0 if reduced else j+1
        idx=np.flatnonzero(A[start:,k])+start;idx=idx[idx!=j]
        if len(idx): A[idx,k:]=(A[idx,k:]-A[idx,k,None]*A[j,k:])%P
        piv.append(k);j+=1
        if j==n:break
    return A,piv

def rank(A):return len(echelon(A)[1])

def arrangement(a,b,c,g,Y,L,K,mode):
    s=extra(a,b,c,g,Y,L,K) if mode=='mixed' else 0
    small=c-s
    sizes=[g]*small+[g+1]*s
    dest=[None]*c
    if not s:
        if g>1:dest=[(i+1)%c for i in range(c)]
    elif g==1:
        for i in range(s):dest[small+i]=i%small
    else:
        q=min(Y//(g*(g+1)),(b-2*g)//(g+1))
        if small>=2 and s<=q*small:
            for i in range(small):dest[i]=(i+1)%small
            for i in range(s):dest[small+i]=i%small
        else:
            assert s<=small and Y>=L-2*g
            cycle=[]
            for i in range(small):
                cycle.append(i)
                if i<s:cycle.append(small+i)
            for i,j in zip(cycle,cycle[1:]+cycle[:1]):dest[i]=j
    return sizes,dest

def check(a,b,c,mode,seed):
    L,r,E,g,Y,K,S,k,*_=arith(a,b,c)
    sizes,dest=arrangement(a,b,c,g,Y,L,K,mode)
    m=sum(sizes);assert m<=r
    rng=np.random.default_rng(seed)
    x=rng.integers(1,P,(r,a));y=rng.integers(1,P,(r,b))
    rad=np.einsum('ij,ik->ijk',x,y).reshape(r,a*b)%P
    RR,piv=echelon(rad,True);assert len(piv)==r
    free=[i for i in range(a*b) if i not in piv]
    def quot(w):
        w=np.asarray(w).reshape(-1,a*b)%P
        return (w[:,free]-w[:,piv]@RR[:r,free])%P
    Ix=np.eye(a,dtype=np.int64);Iy=np.eye(b,dtype=np.int64)
    R=[quot([np.outer(Ix[j],y[i]) for j in range(1,a)]+[np.outer(x[i],Iy[j]) for j in range(1,b)]) for i in range(r)]
    groups=[];start=0
    for size in sizes:groups.append(list(range(start,start+size)));start+=size
    cross=[];tang=[]
    for grp in groups:
        C=quot([np.outer(x[i],y[j]) for i in grp for j in grp if i!=j]) if len(grp)>1 else np.empty((0,E),np.int64)
        T=np.vstack([R[i] for i in grp]);t=len(grp)
        assert rank(T)==t*L-t*(t-1)
        cross.append(C);tang.append(T)
    for i,T in enumerate(tang):
        C=[cross[j] for j in range(c) if dest[j]==i]
        assert rank(np.vstack([T]+C))==rank(T)+sum(len(w) for w in C)
    # Actual shared-factor specialization; the radial quotient is fixed.
    Z=np.zeros((r,c),np.int64)
    for j,grp in enumerate(groups):
        for h,i in enumerate(grp):
            Z[i,j]=1
            if dest[j] is not None:Z[i,dest[j]]=h+1
    if m<r:Z[m:]=rng.integers(0,P,(r-m,c))
    M=np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(m)])
    rk=rank(M);assert rk==m*L,(a,b,c,rk,m*L)
    full=None
    if m<r and a*b*c<2500:
        F=np.vstack([np.einsum('j,kl->kjl',Z[i],R[i]).reshape(L,c*E) for i in range(r)])
        full=rank(F)
    print((a,b,c),mode,'g,Y',g,Y,'m,r',m,r,'subset quotient rank',rk,'/',m*L,'full-specialized quotient rank',full,'/',c*E,flush=True)

if __name__=='__main__':
    for i,(a,b,c,mode) in enumerate([(5,6,7,'mixed'),(6,6,10,'mixed'),(7,19,24,'mixed'),(8,8,9,'base'),(10,10,11,'base'),(13,16,17,'mixed')]):
        check(a,b,c,mode,20261215+i)

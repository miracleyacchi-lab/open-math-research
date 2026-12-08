"""Independent column conormal test, using actual shared x_i,y_i and coordinate z_i."""
import numpy as np
from verify import rref, rank

def kernel(A,P):
    R,piv=rref(A,P); fs=[i for i in range(R.shape[1]) if i not in piv]
    K=np.zeros((len(fs),R.shape[1]),dtype=np.int64)
    for j,i in enumerate(fs):K[j,i]=1;K[j,piv]=-R[:len(piv),i]%P
    return K

def check(d,b,t,c,P,seed):
    rng=np.random.default_rng(seed); X=rng.integers(0,P,(t,d));Y=rng.integers(0,P,(t,b));A=np.eye(d,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    pairs=np.einsum('ta,tb->tab',X,Y).reshape(t,d*b)
    free=kernel(pairs,P).reshape(-1,d,b); n=d*b-t; assert len(free)==n
    blocks=[]
    for i in range(t):
        M=np.vstack((pairs,np.einsum('a,ib->iab',X[i],B).reshape(b,-1),np.einsum('ia,b->iab',A,Y[i]).reshape(d,-1)))
        K=kernel(M,P).reshape(-1,d,b); assert len(K)==(d-1)*(b-1)-(t-1)
        blocks.append(K)
    blocks.extend([free]*(c-t))
    D=sum(map(len,blocks));E=(D+d-1)//d
    ys=rng.integers(0,P,(E,b));zs=rng.integers(0,P,(E,c))
    M=np.vstack([(np.einsum('qab,eb->qea',K,ys)*zs[:,i][None,:,None]).reshape(len(K),E*d)%P for i,K in enumerate(blocks)])
    rr=rank(M,P);assert rr==D,(d,b,t,c,P,D,rr)
    print('actual column conormal',d,b,t,c,'GF',P,'E',E,'rank',rr,'/',D,flush=True)

if __name__=='__main__':
    for P in (1009,1013):check(8,8,46,47,P,827)
    check(8,8,46,138,1009,828)

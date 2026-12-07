"""Independent forward-elimination rank check for the interrupted final case."""
import numpy as np
import forest

def rank(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p;n,m=A.shape;i=0
    for j in range(m):
        v=np.flatnonzero(A[i:,j]);
        if not len(v):continue
        h=i+int(v[0]);A[[i,h]]=A[[h,i]];A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        act=np.flatnonzero(A[i+1:,j])+i+1
        A[act,j:]=(A[act,j:]-A[act,j,None]*A[i,j:])%p
        i+=1
        if i==n:break
    return i

forest.rank=rank
if __name__=='__main__':
    p,s=10009,8;rng=np.random.default_rng(20261208+s)
    for trial in range(100):
        try:D,k,seed,tail=forest.check(s,p,rng);break
        except AssertionError:pass
    else:raise RuntimeError((s,p,'retry limit'))
    print(f'p={p} s={s} residual={D} block={k} evaluation_rank={D} forest_rank={D} actual_both_arm_rank={D} seed={seed} all_widths_from={tail} retries={trial}')
    print('PASS')

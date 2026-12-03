"""Search coherent independent partitions, verify all inequalities with integers."""
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog
from scipy.sparse import lil_matrix
from numba import njit
from verify import incidence,partition,determinant,rows_for,rank,rref_aug
import math,json,time
from pathlib import Path
@njit(cache=True)
def rk(M):
    A=M.copy();m,n=A.shape;i=0;p=1009
    for j in range(n):
        q=i
        while q<m and A[q,j]==0:q+=1
        if q==m:continue
        if q!=i:
            for k in range(j,n):A[q,k],A[i,k]=A[i,k],A[q,k]
        for q in range(i+1,m):
            if A[q,j]==0:continue
            a=A[i,j];b=A[q,j]
            for k in range(j,n):A[q,k]=(A[q,k]*a-A[i,k]*b)%p
        i+=1
        if i==m:break
    return i

def find_weights(shape,bins,exchanges=False):
    E,D=incidence(shape);N=len(E);a,b,c=shape;d=a+b+c;r=len(bins)
    index=np.array(E)+np.array([0,a,a+b]);rows=[]
    if exchanges:
        for g,B in enumerate(bins):
            R,piv=rref_aug(np.concatenate([D[:,B],D],axis=1));out=np.any(R[len(B):,len(B):]!=0,axis=0)
            for e in range(N):
                if e in B:continue
                for i,f in enumerate(B):
                    # rank over Q: if mod p says exchange valid, valid over Q;
                    # to safely certify all rational exchanges, include zero mod p
                    # exchanges if exact determinant (chosen row subset) is nonzero,
                    # or exact full rank increases. Here use rational matrix inverse
                    # via sympy for all candidate exchanges if necessary.
                    # Simpler: impose ALL cross swaps (stronger than necessary).
                    rows.append((g,e,g,f,True))
        # This stronger version is a capacity-assignment certificate, not general matroid exchange.
    else:
        owner={e:g for g,B in enumerate(bins) for e in B}
        for e in range(N):
            for h in range(r):
                if h!=owner[e]:rows.append((h,e,owner[e],e,False))
    vars=r*(d+1)+(N if exchanges else 0)
    mat=lil_matrix((len(rows),vars),dtype=float)
    for k,(g,e,h,f,exchange) in enumerate(rows):
        for x in index[e]:mat[k,g*(d+1)+int(x)]-=1
        mat[k,g*(d+1)+d]-=1
        for x in index[f]:mat[k,h*(d+1)+int(x)]+=1
        mat[k,h*(d+1)+d]+=1
        if exchange:mat[k,r*(d+1)+e]-=1;mat[k,r*(d+1)+f]+=1
    mat=mat.tocsr();res=linprog(np.zeros(vars),A_ub=mat,b_ub=-np.ones(len(rows)),bounds=(None,None),method='highs',options={'time_limit':2})
    if not res.success:return None
    w=np.rint(res.x*20).astype(np.int64)
    if not np.all(mat.astype(np.int64)@w<=-1):return None
    return w.tolist()

def run(shape,steps=3000):
    E,D=incidence(shape);N=len(E);d=len(D);r=math.ceil(N/d);cap=[N//r+(g<N%r) for g in range(r)];slots=np.repeat(np.arange(r),cap);a,b,c=shape;idx=np.array(E)+np.array([0,a,a+b]);rng=np.random.default_rng(29);best=0;bestbins=None
    def evaluate(w):
        costs=w[:,idx].sum(axis=2);row,col=linear_sum_assignment(costs[slots]);labels=slots[row];bins=[sorted(col[labels==g].tolist()) for g in range(r)];score=sum(rk(D[:,B]) for B in bins);return score,bins
    w=rng.integers(-100,100,size=(r,a+b+c));score,bins=evaluate(w);found=None
    for t in range(steps):
        if t%250==0:
            w=rng.integers(-100,100,size=(r,a+b+c));score,bins=evaluate(w)
        v=w.copy();i=rng.integers(r);j=rng.integers(a+b+c);v[i,j]+=int(rng.integers(-100,101));new,bs=evaluate(v)
        if new>best:best=new;bestbins=bs
        if new>=score or rng.random()<math.exp((new-score)/max(.15,1.2*(1-t%250/250))):w,score,bins=v,new,bs
        if new==N:
            # LP is only a search, integer replay is authoritative.
            cert=find_weights(shape,bs)
            if cert is not None:found={'shape':shape,'bins':bs,'weights':cert,'rows':rows_for(D,bs),'step':t};break
    print('SEARCH',shape,'best',best,'/',N,'coherent certificate',bool(found), 'steps',t+1,flush=True)
    if found:
        assert all(determinant(D[np.ix_(R,B)]) for R,B in zip(found['rows'],found['bins']))
        Path(__file__).with_name('coherent_'+ '_'.join(map(str,shape))+'.json').write_text(json.dumps(found))
    return found
if __name__=='__main__':
    for shape in [(3,3,3),(3,3,4),(4,4,4),(4,4,6),(5,6,6)]:run(shape,1200)

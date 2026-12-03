"""Actual common grid factors; first-order residual matrix (integer mod p)."""
import itertools, math, random, json
import numpy as np
from audit import rank,allocations

def null(A,p):
    A=A.copy()%p;n,m=A.shape;r=0;piv=[]
    for j in range(m):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]); A[[i,r]]=A[[r,i]]; A[r]=(A[r]*pow(int(A[r,j]),-1,p))%p
        coeff=A[:,j].copy();coeff[r]=0
        A=(A-coeff[:,None]*A[r])%p
        piv.append(j);r+=1
        if r==n:break
    free=[j for j in range(m) if j not in piv]
    K=np.zeros((m,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-A[:r,free]%p
    assert not np.any(A@K%p)
    return K

def inverse(A,p):
    n=A.shape[0];B=np.concatenate([A.copy()%p,np.eye(n,dtype=np.int64)],axis=1)
    for j in range(n):
        i=j+int(np.flatnonzero(B[j:,j])[0]);B[[j,i]]=B[[i,j]]
        B[j]=B[j]*pow(int(B[j,j]),-1,p)%p
        z=B[:,j].copy();z[j]=0;B=(B-z[:,None]*B[j])%p
    assert np.array_equal(B[:,:n],np.eye(n,dtype=np.int64))
    return B[:,n:]

def pivots(A,p):
    A=A.copy()%p;n,m=A.shape;r=0;ids=[]
    for j in range(m):
        nz=np.flatnonzero(A[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]);A[[r,i]]=A[[i,r]];A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        A[r+1:]=(A[r+1:]-A[r+1:,j:j+1]*A[r])%p;ids.append(j);r+=1
        if r==n:break
    return ids

def run(dims,g,seed,p,full=False,second=True):
    d=tuple(x//y for x,y in zip(dims,g));N=math.prod(d);r=math.prod(g)
    assert N==sum(dims)-2
    cells=list(itertools.product(*(range(k) for k in g)))
    lookup={cell:i for i,cell in enumerate(cells)}
    rng=random.Random(seed)
    base=[]; delta=[]
    for pt in cells:
        v=[];dv=[]
        for axis in range(3):
            x=np.zeros(dims[axis],dtype=np.int64)
            lo=pt[axis]*d[axis];x[lo:lo+d[axis]]=[1]+[rng.randrange(p) for _ in range(d[axis]-1)]
            v.append(x);dv.append(np.array([rng.randrange(p) for _ in range(dims[axis])],dtype=np.int64))
        base.append(v);delta.append(dv)
    # Each column is assigned to its exact support at eps=0, using the standard gauge.
    colsets=[[] for _ in cells]
    for point,pt in enumerate(cells):
        for axis in range(3):
            for k in range(dims[axis]):
                if axis!=0 and k==pt[axis]*d[axis]:continue
                s=list(pt);s[axis]=k//d[axis]
                colsets[lookup[tuple(s)]].append((point,axis,k))
    assert all(len(x)==N for x in colsets)
    def col(point,axis,k,target,order):
        if k//d[axis]!=target[axis]:return np.zeros(N,dtype=np.int64)
        sl=[slice(target[i]*d[i],(target[i]+1)*d[i]) for i in range(3)]
        v=[base[point][i][sl[i]] for i in range(3)]
        dv=[delta[point][i][sl[i]] for i in range(3)]
        v[axis]=np.eye(d[axis],dtype=np.int64)[k%d[axis]]
        others=[i for i in range(3) if i!=axis]
        ans=np.zeros(N,dtype=np.int64)
        for changed in itertools.combinations(others,order):
            xs=[dv[i] if i in changed else v[i] for i in range(3)]
            ans+=np.einsum('i,j,k->ijk',*xs).reshape(-1)
        return ans%p
    local=[];Ks=[];Ls=[]
    for i,c in enumerate(cells):
        M=np.column_stack([col(*x,c,0) for x in colsets[i]])
        K=null(M,p);L=null(M.T,p).T
        assert not np.any(M@K%p) and not np.any(L@M%p) and K.shape[1]==L.shape[0]
        local.append(M);Ks.append(K);Ls.append(L)
    sizes=[K.shape[1] for K in Ks];offset=np.cumsum([0]+sizes);D=int(offset[-1]);C=np.zeros((D,D),dtype=np.int64)
    for i,c in enumerate(cells):
        if not sizes[i]:continue
        for j,s in enumerate(cells):
            if not sizes[j] or sum(x!=y for x,y in zip(c,s))!=1:continue
            B=np.column_stack([col(*x,c,1) for x in colsets[j]])
            C[offset[i]:offset[i+1],offset[j]:offset[j+1]]=Ls[i]@B@Ks[j]%p
    # Diagonal derivative can never repair rank at a generic within-block base, but compute it too.
    for i,c in enumerate(cells):
        if sizes[i]:
            B=np.column_stack([col(*x,c,1) for x in colsets[i]])
            C[offset[i]:offset[i+1],offset[i]:offset[i+1]]=Ls[i]@B@Ks[i]%p
    rr=rank(C,p) if D else 0
    out=dict(dims=dims,g=g,local=d,seed=seed,p=p,D=D,transfer_rank=rr,cell_defects=dict((str(k),sizes.count(k)) for k in sorted(set(sizes))))
    if second and rr<D:
        # M0 generalized inverse via pivot rows/columns, block by block.
        MR=np.zeros((r*N,D),dtype=np.int64); LM=np.zeros((D,r*N),dtype=np.int64); C2=np.zeros((D,D),dtype=np.int64)
        for i,c in enumerate(cells):
            for j,s in enumerate(cells):
                distance=sum(x!=y for x,y in zip(c,s))
                si=slice(offset[i],offset[i+1]);sj=slice(offset[j],offset[j+1])
                if distance<=1 and (sizes[i] or sizes[j]):
                    B=np.column_stack([col(*x,c,1) for x in colsets[j]])
                    if sizes[j]:MR[i*N:(i+1)*N,sj]=B@Ks[j]%p
                    if sizes[i]:LM[si,j*N:(j+1)*N]=Ls[i]@B%p
                if distance<=2 and sizes[i] and sizes[j]:
                    B=np.column_stack([col(*x,c,2) for x in colsets[j]])
                    C2[si,sj]=Ls[i]@B@Ks[j]%p
        for i,A in enumerate(local):
            pc=pivots(A,p);pr=pivots(A[:,pc].T,p)
            inv=inverse(A[np.ix_(pr,pc)],p)
            C2=(C2-LM[:,i*N+np.array(pc)]@inv@MR[i*N+np.array(pr),:])%p
        R2=null(C,p);L2=null(C.T,p).T
        second_matrix=L2@C2@R2%p
        out['second_defect']=D-rr;out['second_transfer_rank']=rank(second_matrix,p)
    if full:
        M=np.zeros((r*N,r*N),dtype=np.int64)
        for i,c in enumerate(cells):
            for j,s in enumerate(cells):
                if sum(x!=y for x,y in zip(c,s))>2:continue
                M[i*N:(i+1)*N,j*N:(j+1)*N]=np.column_stack([sum((col(*x,c,k) for k in range(3)),start=np.zeros(N,dtype=np.int64))%p for x in colsets[j]])
        out['full_rank_eps1']=rank(M,p)
        out['full_size']=r*N
    return out

def main():
    examples=[((5,6,18),(5,2,2)),((5,5,12),(1,5,3)),((5,6,6),(1,2,6)),((5,6,9),(5,3,1)),((5,12,30),(1,4,10)),((5,12,35),(1,6,7)),((6,6,14),(1,3,7)),((6,6,20),(2,3,4)),((6,8,20),(3,2,5)),((6,10,26),(3,1,13)),((7,10,27),(1,5,9)),((8,12,36),(4,4,4))]
    results=[]
    for d,g in examples:
        for p,seed in [(1009,42),(1013,43)]:
            out=run(d,g,seed,p,full=(math.prod(d)<=600));results.append(out);print(out,flush=True)
    with open('transfer_results.json','w') as f:json.dump(results,f,indent=2)
if __name__=='__main__':main()

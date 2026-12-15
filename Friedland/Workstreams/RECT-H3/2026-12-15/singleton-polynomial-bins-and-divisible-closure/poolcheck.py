from pathlib import Path
import sys,importlib.util
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39'),str(base)]
sp=importlib.util.spec_from_file_location('g41p',base/'../h3_g41/check.py');lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank;inv=lib.inv;rank_reduce=lib.rank_reduce
from collections import Counter
def raw(Y,t,v,Q):
    K=Y.shape[0]-1-sum(q.shape[0]-1 for q in Q);M=Y.shape[1]
    # Q are actual full maps applied to source columns; all share ordinary gamma
    out=[]
    f=sum(q.shape[0]-1 for q in Q)
    for i in range(M):
        ids=[j for j in range(M) if j!=i];dt=t[ids]-t[i];dv=v[ids]-v[i]
        H=[]
        for q in Q:
            U=kernel(q[:,i].reshape(1,-1))
            if U.shape[1]!=q.shape[0]-1:return
            H.append((q[:,ids]*dt[None,:]%P).T@U%P)
        H=np.column_stack(H) if H else np.zeros((M-1,0),dtype=np.int64)
        J=kernel(H.T)
        if J.shape!=(M-1,M-1-f):return
        rows=[Y[:K,i]]
        rows.extend((Y[:K,ids]@(dv[:,None]*J%P)%P).T)
        out.append(rows)
    return np.array(out,dtype=np.int64)
def matrix(rows,z):
    return np.einsum('irk,il->irkl',rows,z).reshape(rows.shape[0]*rows.shape[1],rows.shape[2]*z.shape[1])%P
def independent_rows(A,r):
    rr,_,piv=rank_reduce(A.T)
    assert rr==r
    return A[piv]
def rotate_to(R,K,coords):
    r=len(coords);rows=[v.copy() for v in R]
    for e in np.eye(K,dtype=np.int64):
        if len(rows)==K:break
        if rank(np.array(rows+[e]))>len(rows):rows.append(e)
    V=np.array(rows);E=np.eye(K,dtype=np.int64)[coords+[i for i in range(K) if i not in coords]]
    assert V.shape==(K,K)
    return (inv(V)@E%P).T
def test(K,ks,ds,seed):
    rng=np.random.default_rng(seed);f=sum(k-1 for k in ks);B=K+1+f;assert f>=K-1
    cc=[(f+d+1)*(d+1) for d in ds];lam=[c//K for c in cc];rem=[c%K for c in cc]
    tdim=max(1,(sum(rem)+K-1)//K);L=sum(lam)+tdim
    if not sum(rem):return
    offset=0;cursor=0;allrows=[];seen=[]
    for h,d in enumerate(ds):
        M=f+d+1;assert M<=B and d<K-1
        for _ in range(12):
            Y=rng.integers(0,P,(B,M),dtype=np.int64);Y[K,:]=1
            if rank(Y)!=M:continue
            Q=[];k0=K+1
            for k in ks:Q.append(np.vstack([Y[K],Y[k0:k0+k-1]]));k0+=k-1
            t=np.arange(1,M+1);v=rng.integers(0,P,M,dtype=np.int64);rows=raw(Y,t,v,Q)
            if rows is None:continue
            Z=rng.integers(0,P,(M,lam[h]+1),dtype=np.int64)
            a=matrix(rows,Z);ap=matrix(rows,Z[:,:lam[h]])
            if rank(a)==cc[h] and rank(ap)==K*lam[h]:break
        else:raise AssertionError((K,ks,ds,h))
        residual=kernel(ap.T).T@matrix(rows,Z[:,[-1]])%P if rem[h] else np.zeros((0,K),dtype=np.int64)
        coords=[(cursor+j)%K for j in range(rem[h])];cursor+=rem[h];seen.extend(coords)
        if rem[h]:
            U=rotate_to(independent_rows(residual,rem[h]),K,coords);Y[:K]=U@Y[:K]%P
            rr=raw(Y,t,v,Q);assert np.array_equal(rr,rows@U.T%P);rows=rr
            residue=kernel(matrix(rows,Z[:,:lam[h]]).T).T@matrix(rows,Z[:,[-1]])%P
            assert not np.any(residue[:,[j for j in range(K) if j not in coords]]) and rank(residue)==rem[h]
        fullz=np.zeros((M,L),dtype=np.int64);fullz[:,offset:offset+lam[h]]=Z[:,:lam[h]]
        direction=np.array([pow(h+1,j,P) for j in range(tdim)],dtype=np.int64)
        fullz[:,sum(lam):]=Z[:,[-1]]*direction[None,:]%P
        allrows.append(matrix(rows,fullz));offset+=lam[h]
    r=rank(np.vstack(allrows));want=min(sum(cc),K*L);assert r==want,(K,ks,ds,r,want)
    return r,cc,lam,rem,tdim
if __name__=='__main__':
    co=Counter()
    for K,ks,ds in [(5,[3,3],[1,2,3]),(6,[4,3],[1,2,3]),(7,[4,4],[1,2,3,4]),(8,[5,4],[1,2,3,4]),(9,[4,4,3],[1,2,3,4]),(5,[4,3],[1,1,2,2])]:
        out=test(K,ks,ds,4908+K+sum(ds));print('actual shared full maps',K,ks,ds,out,flush=True)
        if out:co['pool']+=1;co['fractional donors']+=sum(x>0 for x in out[3])
    print('PASS',co,flush=True)

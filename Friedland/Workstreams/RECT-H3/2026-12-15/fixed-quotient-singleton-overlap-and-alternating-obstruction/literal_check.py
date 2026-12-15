from pathlib import Path
import json,sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import poolcheck as helper
lib=helper.lib;np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank
def construct(A,B,C,M,F,T,seed):
    rng=np.random.default_rng(seed)
    Y=[rng.integers(0,P,(B,m),dtype=np.int64) for m in M];Z=[rng.integers(0,P,(m,C),dtype=np.int64) for m in M]
    Q=[kernel(y.T).T for y in Y];vs=[rng.integers(0,P,m,dtype=np.int64) for m in M];rows=[[] for _ in M]
    for h,m in enumerate(M):
        g=T[h];f=F[h];tt=np.arange(1,m+1);v=vs[h]
        for i in range(m):
            ids=[j for j in range(m) if j!=i];dt=tt[ids]-tt[i];dv=v[ids]-v[i]
            U=kernel((Q[f]@Y[h][:,i]%P).reshape(1,-1))
            H=(Q[f]@Y[h][:,ids]%P*dt[None,:]%P).T@U%P
            J=kernel(H.T)
            if J.shape!=(m-1,m-(B-M[f])):return
            rr=(Q[g]@Y[h][:,ids]%P@(dv[:,None]*J%P)%P).T
            rows[g].extend((y,Z[h][i]) for y in rr)
    ranks=[]
    for g in range(A):
        inc=[h for h in range(A) if F[h]==g];S=kernel(np.concatenate([Z[g]]+[Z[h] for h in inc],axis=0));ell=S.shape[1]
        if not ell:ranks.append((0,0));continue
        r=[np.outer(y,z@S%P).ravel()%P for y,z in rows[g]]
        for h in range(A):
            if h==g or h in inc:continue
            r.extend(np.outer(Q[g]@Y[h][:,i]%P,Z[h][i]@S%P).ravel()%P for i in range(M[h]))
        rk=rank(r);need=(B-M[g])*ell
        if rk!=need:return
        ranks.append((rk,need))
    owners=[]
    for h,m in enumerate(M):
        for i in range(m):
            x=np.zeros(A,dtype=np.int64);x[h]=1;x[F[h]]=17*(i+1)%P;x[T[h]]=17*23*vs[h][i]%P
            owners.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,dict(shape=[A,B,C],owners=owners)
if __name__=='__main__':
    results=[]
    for A,B,C,params in json.loads((base/'graphs.json').read_text()):
        M,F,T,detail=params
        for i in range(16):
            r=construct(A,B,C,M,F,T,5079+A+B+C+i)
            if r:break
        assert r,(A,B,C)
        print('actual normalized',A,B,C,r[0], 'retry',i,flush=True);results.append(r[1])
    (base/'literal.json').write_text(json.dumps(results,separators=(',',':')))
    for w in results:lib.verify(w)
    print('PASS',flush=True)

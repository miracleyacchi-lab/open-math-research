from pathlib import Path
import sys,importlib.util,json
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39'),str(base)]
sp=importlib.util.spec_from_file_location('g41',base/'../h3_g41/check.py');lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank;inv=lib.inv;rank_reduce=lib.rank_reduce
from gate import bins,choose,standard,gate
def verify_line(A,B,C,M,F,T,layers,seed,partial=None,powers=None):
    rng=np.random.default_rng(seed);R=sum(M);K=[B-m for m in M]
    Y=[rng.integers(P,size=(B,m),dtype=np.int64) for m in M];Z=[rng.integers(P,size=(m,C),dtype=np.int64) for m in M]
    Q=[kernel(y.T).T for y in Y]
    marks=[[g for g,n in sorted(ts.items()) for _ in range(n)] for ts in T]
    level={g:l for l,gs in enumerate(layers) for g in gs}
    rows=[[] for _ in M];checks=0;marked_eval=0;nonzero=0
    for h in range(A):
        m=M[h];t=np.arange(1,m+1);J0=marks[h];f=sum(K[g]-1 for g in F[h]);assert f+len(J0)<=m-1
        for i in range(m):
            idx=[j for j in range(m) if j!=i];dq=t[idx]-t[i]
            blocks=[]
            for g in F[h]:
                U=kernel((Q[g]@Y[h][:,i]%P).reshape(1,-1))
                if U.shape!=(K[g],K[g]-1):return
                blocks.append((Q[g]@Y[h][:,idx]%P*dq[None,:]%P).T@U%P)
            H=np.column_stack(blocks) if blocks else np.zeros((m-1,0),dtype=np.int64)
            J=kernel(H.T)
            if J.shape!=(m-1,m-1-f):return
            if partial is not None and partial[h] is not None:
                g=partial[h]
                for w in J.T:
                    dv=np.array([(pow(int(t[j]),powers[h],P)-pow(int(t[i]),powers[h],P))%P for j in idx],dtype=np.int64)
                    v=Q[g]@(Y[h][:,idx]@(dv*w%P)%P)%P
                    rows[g].append((v,Z[h][i]))
            jj=[j for j in range(len(J0)) if j!=i]
            if not jj:continue
            loc=[idx.index(j) for j in jj];E=J[loc];rr,_,piv=rank_reduce(E)
            if rr!=len(jj):return
            W=np.zeros((J.shape[1],len(jj)),dtype=np.int64);W[piv,:]=inv(E[:,piv]);W=J@W%P
            assert np.array_equal(W[loc],np.eye(len(jj),dtype=np.int64))
            dest=J0[i] if i<len(J0) else None
            for jjidx,j in enumerate(jj):
                g=J0[j]
                if dest is not None and level[dest]>=level[g]:continue
                marked_eval+=dest is not None
                for f2 in set(J0):
                    coef=np.array([int(k<len(J0) and J0[k]==f2)-int(dest==f2) for k in idx],dtype=np.int64)
                    v=Q[f2]@(Y[h][:,idx]@(coef*W[:,jjidx]%P)%P)%P
                    if f2==dest:nonzero+=bool(v.any())
                    else:
                        ex=Q[g]@Y[h][:,j]%P if f2==g else np.zeros(K[f2],dtype=np.int64)
                        assert np.array_equal(v,ex);checks+=1
                    if f2==g:rows[g].append((v,Z[h][i]))
    ranks=[]
    for g in range(A):
        fs=[h for h in range(A) if g in F[h]];S=kernel(np.concatenate([Z[g]]+[Z[h] for h in fs],axis=0));ell=S.shape[1]
        if not ell:ranks.append((g,0,0));continue
        rr=[np.outer(v,z@S%P).ravel()%P for v,z in rows[g]]
        for h in range(A):
            if h==g or h in fs:continue
            for i in range(M[h]):rr.append(np.outer(Q[g]@Y[h][:,i]%P,Z[h][i]@S%P).ravel()%P)
        re=rank(rr)
        if re!=K[g]*ell:return
        ranks.append((g,re,K[g]*ell))
    own=[]
    for h in range(A):
        for i in range(M[h]):
            x=np.zeros(A,dtype=np.int64);x[h]=1
            for g in F[h]:x[g]=17*(i+1)%P
            if i<len(marks[h]):x[marks[h][i]]=17*23%P
            if partial is not None and partial[h] is not None:x[partial[h]]=17*23*pow(i+1,powers[h],P)%P
            own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,checks,marked_eval,nonzero,dict(shape=[A,B,C],owners=own)


if __name__=='__main__':
    witnesses=[]
    for a,b,c in [(5,12,30),(5,17,22),(5,7,11),(5,6,14),(5,9,14),(9,11,48)]:
        R,m,q=standard(a,b,c)
        if not q:
            k=b-m;ww=min(a-1,(m-1)//(k-1));M=[m]*a
        else:
            M,ww=choose(a,b,c)
        assert gate(a,b,c,M,ww)
        F=[{(h+j)%a for j in range(1,ww+1)} for h in range(a)]
        part=[(h+ww+1)%a for h in range(a)] if ww<a-1 else [None]*a
        powers=[1]*a;de=[]
        for h,g in enumerate(part):
            if g is None:continue
            ell=c-sum(M[(g-j)%a] for j in range(ww+1));d=M[h]-1-sum(b-M[j]-1 for j in F[h]);K=b-M[g]
            if ell<=0:continue
            bb=bins(M[h],K,ell,d)
            if bb:
                powers[h]=max(map(len,bb[1:]))
                de.append((h,g,M[h],K,ell,d,powers[h]))
        for t in range(16):
            res=verify_line(a,b,c,M,F,[{} for _ in M],[list(range(a))],4907+a+b+c+t,part,powers)
            if res:break
        assert res,(a,b,c,powers)
        print('actual',a,b,c,'R',R,'bin donors',de,'rank',res[0],'retry',t,flush=True)
        witnesses.append(res[-1])
    (base/'literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:lib.verify(w)
    print('PASS',flush=True)

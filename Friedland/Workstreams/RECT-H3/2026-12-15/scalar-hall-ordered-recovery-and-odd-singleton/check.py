import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39')]
import importlib.util
sp=importlib.util.spec_from_file_location('g41check',base/'../h3_g41/check.py');lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
sys.path.insert(0,str(base))
from hall import layout, exact
from ordered import order
sys.path.insert(0,str(base))
from family import explicit
from odd import candidate
import json
np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank;inv=lib.inv;rank_reduce=lib.rank_reduce
def mixed_norm(Y,W,Qm,fq,i):
    D=W.shape[1];chunks=[];f=0
    for qs in fq:
        k=qs[0].shape[0];ords=np.stack([p@Y[:,i]%P for p in qs]);U=kernel(ords)
        if U.shape!=(k,k-len(qs)):return
        chunks.append(Qm.T@qs[0].T@U%P);f+=k-len(qs)
    H=np.concatenate(chunks,axis=1) if chunks else np.zeros((D,0),dtype=np.int64)
    J=kernel(H.T)
    if J.shape==(D,D-f):return J

def test(A,B,C,M,F,T,layers,seed,M0=None,G0=()):
    rng=np.random.default_rng(seed);s=len(M);K=[2*B-z for z in M];D=[z-B for z in M];allM=M+([M0] if M0 is not None else [])
    Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in allM];t=[np.arange(1,z+1) for z in M];Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in allM]
    Q=[lib.quotient_from(y,tt) for y,tt in zip(Y,t)]
    if M0 is not None:Q.append((kernel(Y[s].T).T,))
    W=[kernel(y) for y in Y[:s]];Qm=[y@(tt[:,None]*w)%P for y,tt,w in zip(Y,t,W)]
    marks=[[g for g,z in sorted(ts.items()) for _ in range(z)] for ts in T]
    level={g:l for l,gs in enumerate(layers) for g in gs};rows=[[] for _ in M];checks=0;nonzero=0;marked=0
    for h,mks in enumerate(marks):
        js=len(mks);fq=[Q[f] for f in sorted(F[h])]
        if h in G0:fq.append(Q[s])
        assert js<=D[h]-sum(q[0].shape[0]-len(q) for q in fq)
        for i in range(M[h]):
            J=mixed_norm(Y[h],W[h],Qm[h],fq,i)
            if J is None:return
            if not js:continue
            H=W[h]@J%P;E=H[:js];rr,_,piv=rank_reduce(E)
            if rr!=js:return
            R=np.zeros((J.shape[1],js),dtype=np.int64);R[piv,:]=inv(E[:,piv]);ww=H@R%P
            assert np.array_equal(ww[:js],np.eye(js,dtype=np.int64))
            dest=mks[i] if i<js else None
            for j,g in enumerate(mks):
                if dest is not None and level[dest]>=level[g]:continue
                marked+=dest is not None
                for f in set(mks):
                    coeff=np.array([((int(k<js and mks[k]==f)-int(dest==f))*pow(int(t[h][k]-t[h][i])%P,-1,P))%P if k!=i else 0 for k in range(M[h])],dtype=np.int64)
                    v=Q[f][0]@(Y[h]@(coeff*ww[:,j]%P)%P)%P
                    ex=(Q[g][0]@Y[h][:,j]*pow(int(t[h][j]-t[h][i])%P,-1,P))%P if f==g else np.zeros(K[f],dtype=np.int64)
                    if f==dest:nonzero+=bool(v.any())
                    else:assert np.array_equal(v,ex);checks+=1
                    if f==g:rows[g].append((v,Z[h][i]))
    ranks=[]
    for g,q in enumerate(Q):
        fs=[h for h in range(s) if (g in F[h] if g<s else h in G0)]
        S=kernel(np.concatenate([Z[g]]+[Z[h] for h in fs],axis=0));l=S.shape[1];k=q[0].shape[0]
        if not l or not k:ranks.append((g,0,0));continue
        rr=[np.outer(v,z@S%P).ravel()%P for v,z in (rows[g] if g<s else [])]
        for h,mm in enumerate(allM):
            if h==g or h in fs:continue
            for i in range(mm):
                for p in q:rr.append(np.outer(p@Y[h][:,i]%P,Z[h][i]@S%P).ravel()%P)
        v=rank(rr)
        if v!=k*l:return
        ranks.append((g,v,k*l))
    own=[]
    for h in range(s):
        for i in range(M[h]):
            x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,t[h][i]]
            for g in F[h]:x[2*g]=17*t[h][i]**2%P
            if h in G0:x[2*s]=17*t[h][i]**2%P
            if i<len(marks[h]):x[2*marks[h][i]]=17*23%P
            own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    if M0 is not None:
        for i in range(M0):
            x=np.zeros(A,dtype=np.int64);x[-1]=1
            own.append([x.tolist(),Y[s][:,i].tolist(),Z[s][i].tolist()])
    return ranks,checks,marked,nonzero,{'shape':[A,B,C],'owners':own}

if __name__=='__main__':
    cases=[(8,7,34,[10,10,10,11],[{1},{2},{3},{0}],[{2:1},{0:1},{0:1,1:1},{1:1,2:1}],[[0,1,2,3]],None,()),(8,12,58,[18,19,18,19],[{1},{2},{3},{0}],[{2:1,3:2},{0:3},{0:1,1:2},{2:3}],[[0,2],[1,3]],None,())]
    for c in [(2,1,6,2,1),(3,2,5,3,0)]:
        A,B,C,M,F,T=explicit(*c);cases.append((A,B,C,M,F,T,[list(range(len(M)))],None,()))
    for A,B,C,M0 in [(7,5,20,3),(11,5,33,4),(9,7,38,4)]:
        M,F,G0,T,ell=candidate(A,B,C,M0);cases.append((A,B,C,M,F,T,[list(range(len(M)))],M0,G0))
    witnesses=[]
    for k,(A,B,C,M,F,T,layers,M0,G0) in enumerate(cases):
        for j in range(20):
            res=test(A,B,C,M,F,T,layers,4709+k+100*j,M0,G0)
            if res:break
        assert res,(A,B,C)
        print('actual',A,B,C,'normalized ranks',res[0],'isolations',res[1],'marked evaluations',res[2],'nonzero earlier corrections',res[3],'retry',j,flush=True)
        if k in (0,1,4,5,6):witnesses.append(res[-1])
    (base/'literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:lib.verify(w)
    print('PASS',flush=True)

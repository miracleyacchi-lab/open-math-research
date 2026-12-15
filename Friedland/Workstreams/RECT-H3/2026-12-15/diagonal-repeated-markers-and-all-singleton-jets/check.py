from pathlib import Path
import sys,importlib.util,json
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39'),str(base)]
sp=importlib.util.spec_from_file_location('g41',base/'../h3_g41/check.py');lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
np=lib.np;P=lib.P;kernel=lib.kernel;rank=lib.rank;inv=lib.inv;rank_reduce=lib.rank_reduce
from packed import layout
sys.path.insert(0,str(base))
from family import line,narrow
from allline import choose,test
def local(seed):
    rng=np.random.default_rng(seed)
    count=0;repeat=0
    for _ in range(500):
        K=int(rng.integers(3,10));l=int(rng.integers(1,10));N=l+int(rng.integers(0,20));r=[0]*K;mk=[];re=[]
        for i in range(N):
            avail=[a for a in range(K-2) if r[a]<l]
            if avail and rng.random()<.45:
                a=int(rng.choice(avail));mk.append(a);re.append(set());r[a]+=1
            else:
                aa=set(map(int,rng.choice(avail,size=int(rng.integers(min(4,len(avail))+1)),replace=False)));mk.append(-1);re.append(aa)
                for a in aa:r[a]+=1
        pairs=layout(K,l,mk,re)
        if pairs is None:continue
        # Use B=K exactly (worst case), diagonal pencil and distinct marker perturbations.
        alpha=np.arange(1,K+1,dtype=np.int64);eps=17
        eye=np.eye(K,dtype=np.int64)
        # verify determinant polynomial at one of 5 nonzero eps; at eps=0 normalized rows are coordinate witness
        for e in [0,eps,19,23,29,31]:
            rows=[];yy=[]
            for i,pp in enumerate(pairs):
                if mk[i]>=0:
                    a=mk[i];b=pp[1] if len(pp)>1 else a
                    y=eye[a].copy()
                    if a!=b:y=(y+e*eye[b]*pow(int(alpha[b]-alpha[a]),-1,P))%P
                    yy.append(y)
                    # projected normalized ordinary rows, second row after division by eps, even at eps=0
                    rr=[y]+([eye[b]] if a!=b else [])
                elif len(pp)==2:
                    a,b=pp;y=eye[a]+eye[b];yy.append(y)
                    rr=[y,alpha*y%P]
                elif len(pp)==1:
                    y=eye[pp[0]];yy.append(y);rr=[y]
                else:yy.append(eye[0]);rr=[]
                z=np.array([pow(i+1,j,P) for j in range(l)],dtype=np.int64)
                rows.extend(np.outer(v,z).ravel()%P for v in rr)
            for i,aa in enumerate(re):
                z=np.array([pow(i+1,j,P) for j in range(l)],dtype=np.int64)
                for a in aa:
                    j=mk.index(a) if a in mk else None
                    # Synthetic reservation may have no corresponding marker; then add e_a independent.
                    v=yy[j] if j is not None else eye[a]
                    rows.append(np.outer(v,z).ravel()%P)
            rr=rank(rows)
            if e==0:assert rr==K*l
            elif rr==K*l:break
        assert e!=0 and rr==K*l
        count+=1;repeat+=sum(a>=0 for a in mk)>K
    print('local diagonal B=K rank witnesses',count,'p>K',repeat,flush=True)

def verify_line(A,B,C,M,F,T,layers,seed,partial=None):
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
                    v=Q[g]@(Y[h][:,idx]@(dq*w%P)%P)%P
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
            if partial is not None and partial[h] is not None:x[partial[h]]=17*23*(i+1)%P
            own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,checks,marked_eval,nonzero,dict(shape=[A,B,C],owners=own)

if __name__=='__main__':
    local(4809)
    cases=[]
    for A,B,C in [(5,7,13),(7,5,18),(5,6,11),(5,7,22),(5,9,17)]:
        M,F,T,o=choose(A,B,C);cases.append((A,B,C,M,F,T,o,None))
    K,w,d,A=3,3,1,9;A,B,C,R=line(K,w,d,A);M=[R//A]*A;F=[{(h+j)%A for j in range(1,w+1)} for h in range(A)];T=[{} for _ in M];partial=[(h+w+1)%A for h in range(A)]
    cases.append((A,B,C,M,F,T,[list(range(A))],partial))
    witnesses=[]
    for k,(A,B,C,M,F,T,o,part) in enumerate(cases):
        for j in range(10):
            res=verify_line(A,B,C,M,F,T,o,4810+k+100*j,part)
            if res:break
        assert res,(A,B,C)
        print('all-line actual',A,B,C,'normalized',res[0],'isolations',res[1],'marked eval',res[2],'earlier corrections',res[3],'retry',j,flush=True)
        witnesses.append(res[-1])
    # One actual pair example outside old B>=2K-1 requirement.
    # invoke G47's actual normalized routine, not old dimension-bound gate.
    sys.modules.pop("family",None);sys.path.insert(0,str(base/"../h3_g47"))
    sp=importlib.util.spec_from_file_location('g47check',base/'../h3_g47/check.py');g47=importlib.util.module_from_spec(sp);sp.loader.exec_module(g47)
    A,B,C,R=narrow(4);M=[8,9,8,9];F=[{1},{2},{3},{0}];T=[{2:1},{0:1},{0:1},{2:1}]
    for j in range(10):
        r=g47.test(A,B,C,M,F,T,[[0,1,2,3]],4815+j)
        if r:break
    assert r;print('narrow actual',A,B,C,r[0],'retry',j,flush=True);witnesses.append(r[-1])
    (base/'literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:lib.verify(w)
    print('PASS',flush=True)

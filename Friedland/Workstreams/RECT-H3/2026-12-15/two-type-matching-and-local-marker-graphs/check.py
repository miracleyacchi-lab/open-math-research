from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39')]
# Avoid self-import: execute fixed helper module under an alias.
import importlib.util
sp=importlib.util.spec_from_file_location('g41_check',base/'../h3_g41/check.py')
lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
import numpy as np,json
from routing import route,match
from tags import graph
from families import family2
P=lib.P;rank=lib.rank;kernel=lib.kernel;inv=lib.inv;partial=lib.partial;norm_one=lib.norm_one;quotient_from=lib.quotient_from;verify=lib.verify

def test_local(K,d,p,r):
    es=graph(K,d,p,r);B=K;n=(K*d-p*r)//2
    rng=np.random.default_rng(K*10**5+d*10**3+p*10+r)
    P1=np.zeros((K,B),dtype=np.int64);P2=P1.copy()
    for j,(a,b,w) in enumerate(es):P1[a,j]=1;P2[b,j]=1
    edges=[j for j,(a,b,w) in enumerate(es) for _ in range(w)]
    markers=[]
    for a in range(p):
        j=next(j for j in edges if es[j][0]==a)
        edges.remove(j);markers.append(j)
    sel=[j for j in edges if min(es[j][:2])>=p][:r]
    assert len(sel)==r
    for j in sel:edges.remove(j)
    E=markers+sel+edges;assert len(E)==n
    # moment curve: every d distinct labels independent.
    assert n<P
    Z=np.array([[pow(i+1,k,P) for k in range(d)] for i in range(n)],dtype=np.int64)
    rows=[]
    for i,j in enumerate(E):
        rows.extend(np.outer(v,Z[i]).ravel() for v in (P1[:,j],P2[:,j]))
    for a,j in enumerate(markers):
        for i in range(p,p+r):rows.append(np.outer(P1[:,j],Z[i]).ravel())
    assert rank(rows)==K*d

def check(A,B,C,M,F,tags,main,seed,emit=False):
    s=len(M);K=[2*B-m for m in M];D=[m-B for m in M]
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(B,m),dtype=np.int64) for m in M]
    t=[np.arange(1,m+1) for m in M]
    Z=[rng.integers(P,size=(m,C),dtype=np.int64) for m in M]
    Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];Qm=[y@(tt[:,None]*ww)%P for y,tt,ww in zip(Y,t,W)]
    S=[kernel(np.vstack([Z[g]]+[Z[h] for h in range(s) if g in F[h]])) for g in range(s)]
    V=[];tagrows=[[] for g in range(s)];checks=0
    for h in range(s):
        gs=[g for g,amount in sorted(tags[h].items()) for _ in range(amount)];p=len(gs)
        vv={g:np.column_stack((t[h]**2%P,np.zeros(M[h],dtype=np.int64))) for g in F[h]}
        for a,g in enumerate(gs):
            if g not in vv:vv[g]=np.zeros((M[h],2),dtype=np.int64)
            vv[g][a,0]=1
        if main[h] is not None:vv[main[h]]=rng.integers(P,size=(M[h],2),dtype=np.int64)
        V.append(vv)
        for i in range(M[h]):
            J=norm_one(Y[h],t[h],W[h],Qm[h],[Q[g] for g in sorted(F[h])],i)
            if J is None:return
            if i<p or p==0:continue
            N=W[h]@J%P;H=N[:p]
            pi=lib.rank_reduce(H)[2]
            if len(pi)!=p:return
            U=np.zeros((N.shape[1],p),dtype=np.int64);U[pi]=inv(H[:,pi]);T=N@U%P
            assert np.array_equal(T[:p],np.eye(p,dtype=np.int64))
            for g in set(gs):
                coeff=partial(Y[h],t[h],T,np.eye(p,dtype=np.int64),Q[g],vv[g],i)[2:]
                for a,gg in enumerate(gs):
                    expected=Q[g][0]@Y[h][:,a]%P*pow(int(t[h][a]-t[h][i])%P,-1,P)%P if gg==g else np.zeros(K[g],dtype=np.int64)
                    assert np.array_equal(coeff[a],expected);checks+=1
                    if g==gg:tagrows[g].append(np.outer(expected,Z[h][i]@S[g]%P).ravel())
    ranks=[]
    for g in range(s):
        l=S[g].shape[1]
        rows=list(tagrows[g])
        for h in range(s):
            if h==g or g in F[h]:continue
            for i in range(M[h]):
                if main[h]==g:
                    assert not F[h] and not tags[h]
                    v=partial(Y[h],t[h],W[h],np.eye(D[h],dtype=np.int64),Q[g],V[h][g],i)
                else:v=np.array([p@Y[h][:,i]%P for p in Q[g]])
                rows.extend(np.outer(w,Z[h][i]@S[g]%P).ravel() for w in v)
        rk=rank(rows)
        if rk!=K[g]*l:return
        ranks.append(int(rk))
    raw=None
    if emit:
        O=[]
        for h in range(s):
            for i in range(M[h]):
                xx=np.zeros(A,dtype=np.int64);xx[2*h:2*h+2]=[1,t[h][i]]
                for g,v in V[h].items():xx[2*g:2*g+2]=17*v[i]%P
                O.append([xx.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
        raw={'shape':[A,B,C],'owners':O}
    return ranks,checks,raw

if __name__=='__main__':
    for K,d,p,r in [(3,6,1,4),(4,8,2,6),(7,8,5,6),(8,8,6,6),(11,8,8,6),(10,20,7,16),(17,10,13,8)]:
        test_local(K,d,p,r)
    print('PASS 7 explicit coordinate rank tests (up to 17-by-10)',flush=True)
    tests=[]
    for A,B,C in [(6,5,14),(6,5,16),(10,20,38)]:
        z,pl=route(A,B,C);ns,Ms,*_=z;M=[Ms[0]]*ns[0]+[Ms[1]]*ns[1];s=len(M)
        main=[v[0] if v else None for v in match(pl,ns[0])]
        tests.append((A,B,C,M,[set() for _ in M],[{} for _ in M],main))
    tests.append((6,6,15,[7,7,8],[set(),set(),set()],[{1:1},{0:1},{0:1,1:1}],[None]*3))
    M=[16]*5+[17]*2
    tests.append((14,11,64,M,[{(h+1)%7} for h in range(7)],[{2:1},{0:1},{0:1},{1:1},{1:1,2:1},{3:2,4:1},{4:1}],[None]*7))
    a,b,c,M,F,tags=family2(2,6)
    tests.append((a,b,c,M,F,tags,[None]*len(M)))
    raws=[]
    for T in tests:
        A,B,C=T[:3];emit=A*B*C<2000
        for j in range(20):
            z=check(*T,45000+j,emit)
            if z:break
        assert z,T[:3]
        print('actual normalized all targets',T[:3],z[:2],'retry',j,flush=True)
        if z[2]:raws.append(z[2])
    (base/'literal.json').write_text(json.dumps(raws,separators=(',',':')))
    for raw in raws:verify(raw)
    print('PASS literal original tangent and normalized regression',flush=True)

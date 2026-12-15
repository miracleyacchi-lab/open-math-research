from pathlib import Path
import sys,json
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../h3_g39'),str(base/'../h3_g45')]
import importlib.util
sp=importlib.util.spec_from_file_location('g41_check',base/'../h3_g41/check.py')
lib=importlib.util.module_from_spec(sp);sp.loader.exec_module(lib)
import numpy as np
from route import gate
from slotgraph import layout
P=lib.P;rank=lib.rank;kernel=lib.kernel;inv=lib.inv;partial=lib.partial;norm_one=lib.norm_one;quotient_from=lib.quotient_from;verify=lib.verify

def local_rank(B,K,d,rs,groups,mode,cap=None):
    z=layout(B,K,d,rs,groups,cap or {h:d+1 for h in groups},mode)
    if z is None:return
    slots,mt,evals,sets,eps=z;t=len(slots)
    assert t<P
    Z=np.array([[pow(i+1,k,P) for k in range(d)] for i in range(t)],dtype=np.int64)
    edges=sorted(set(slots));assert len(edges)<=B
    Q=[np.zeros((K,B),dtype=np.int64) for _ in range(2)]
    for j,(a,b) in enumerate(edges):
        if a<K:Q[0][a,j]=1
        if b<K:Q[1][b,j]=1
    Y=np.eye(B,dtype=np.int64)[:,[edges.index(v) for v in slots]]
    rows=[]
    for i in range(t):
        rows.extend(np.outer(q@Y[:,i],Z[i]).ravel() for q in Q)
    axes=[]
    for a,j in mt.items():
        axis=slots[j].index(a);axes.append(axis)
        for i in evals[a]:
            rows.append(np.outer(Q[axis]@Y[:,j],Z[i]).ravel())
    rk=rank(rows);assert rk==K*d
    return rk,eps,axes.count(1),len(edges)

def global_check(A,B,C,F,r,seed,emit=False,plan=None,reverse=True):
    if plan is None:plan=gate(A,B,C,F,r)
    if plan is None:return
    M,F,ell,N,D,tags,loc=plan
    s=len(M);K=[2*B-m for m in M];D=[m-B for m in M]
    akeys=[[(g,k) for g,num in sorted(tags[h].items()) for k in range(num)] for h in range(s)]
    Ptot=[len(w) for w in akeys];axis=[{} for _ in range(s)]
    for g in range(s):
        if not loc[g]:continue
        d,p,r0,*_=loc[g];assert r==r0
        ag=[(h,k) for h in range(s) for k in range(tags[h].get(g,0))]
        groups=[h for h,k in ag]
        z=layout(B,K[g],d,[r]*p,groups,{h:M[h]-Ptot[h] for h in groups})
        assert z is not None
        slots,mt,evals,sets,eps=z
        for a,(h,k) in enumerate(ag):axis[h][g,k]=(1-slots[mt[a]].index(a)) if reverse else slots[mt[a]].index(a)
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(B,m),dtype=np.int64) for m in M]
    t=[np.arange(1,m+1) for m in M]
    Z=[rng.integers(P,size=(m,C),dtype=np.int64) for m in M]
    Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];Qm=[y@(tt[:,None]*ww)%P for y,tt,ww in zip(Y,t,W)]
    S=[kernel(np.vstack([Z[g]]+[Z[h] for h in range(s) if g in F[h]])) for g in range(s)]
    V=[];tagrows=[[] for g in range(s)];checks=0
    for h in range(s):
        keys=akeys[h];gs=[g for g,k in keys];p=len(gs)
        vv={g:np.column_stack((t[h]**2%P,np.zeros(M[h],dtype=np.int64))) for g in F[h]}
        for a,(g,k) in enumerate(keys):
            if g not in vv:vv[g]=np.zeros((M[h],2),dtype=np.int64)
            vv[g][a,axis[h][g,k]]=1
        V.append(vv)
        for i in range(M[h]):
            J=norm_one(Y[h],t[h],W[h],Qm[h],[Q[g] for g in sorted(F[h])],i)
            if J is None:return
            if i<p or p==0:continue
            N=W[h]@J%P;H=N[:p];pi=lib.rank_reduce(H)[2]
            if len(pi)!=p:return
            U=np.zeros((N.shape[1],p),dtype=np.int64);U[pi]=inv(H[:,pi]);T=N@U%P
            assert np.array_equal(T[:p],np.eye(p,dtype=np.int64))
            for g in set(gs):
                coeff=partial(Y[h],t[h],T,np.eye(p,dtype=np.int64),Q[g],vv[g],i)[2:]
                for a,(gg,k) in enumerate(keys):
                    expected=Q[g][axis[h][gg,k]]@Y[h][:,a]%P*pow(int(t[h][a]-t[h][i])%P,-1,P)%P if gg==g else np.zeros(K[g],dtype=np.int64)
                    assert np.array_equal(coeff[a],expected);checks+=1
                    if g==gg:tagrows[g].append(np.outer(expected,Z[h][i]@S[g]%P).ravel())
    ranks=[]
    for g in range(s):
        l=S[g].shape[1];rows=list(tagrows[g])
        for h in range(s):
            if h==g or g in F[h]:continue
            for i in range(M[h]):
                v=np.array([p@Y[h][:,i]%P for p in Q[g]])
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
    return ranks,checks,sum(sum(ax.values()) for ax in axis),raw

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--forward',action='store_true');ap.add_argument('--large',action='store_true');ap.add_argument('--skip-literal-verify',action='store_true');args=ap.parse_args()
    from random import Random
    from collections import Counter
    rng=Random(4611);co=Counter()
    for i in range(240):
        K=rng.randrange(3,14);d=rng.randrange(3,12);p=rng.randrange(1,K+1)
        B=rng.choice([K,K+1,2*K+1]);rs=[rng.randrange(1,d) for a in range(p)];groups=[rng.randrange(min(p,3)) for a in range(p)]
        mode=rng.choice(['safe','blanket'])
        z=local_rank(B,K,d,rs,groups,mode)
        if not z:continue
        co['rank']+=1;co['e2 markers']+=z[2];co['odd padding']+=z[1];co['unequal']+=len(set(rs))>1;co['degree one']+=max(rs)==d-1
    print('PASS actual coordinate rank moments',co,flush=True)
    tests=[(16,11,34,[set() for _ in range(8)],11),(14,11,64,[{(h+1)%7} for h in range(7)],14),(6,6,15,[set() for _ in range(3)],6)]
    raws=[]
    for A,B,C,F,r in tests:
        z=None
        for j in range(20):
            z=global_check(A,B,C,F,r,46000+j,A*B*C<(7000 if args.large else 2000),reverse=not args.forward)
            if z:break
        assert z,(A,B,C)
        print('actual all-target normalized',A,B,C,z[:3],'retry',j,flush=True)
        if z[3]:raws.append(z[3])
    (base/('literal_forward.json' if args.forward else 'literal.json')).write_text(json.dumps(raws,separators=(',',':')))
    if not args.skip_literal_verify:
        for raw in raws:verify(raw)
        print('PASS original literal tangent ranks',flush=True)

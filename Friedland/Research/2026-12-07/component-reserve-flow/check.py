"""Literal component reserve specializations plus independent generic residual tests."""
import ast
from pathlib import Path
from random import Random
import numpy as np
from verify import rref,rank,null
from residual import build
from search import certify,components
from star_search import data,whole_capacity_possible,solve

def verify(rec,p):
    a,b,c,r,m,T,flow,proof,x,H=rec
    assert certify(a,c,m,T,flow)==proof
    q,s,pj,_,_=data(a,c,m,T)
    I=[];off=0
    for mg in m:I.append(list(range(off,off+mg)));off+=mg
    rng=Random(1207123+p+a*101+b)
    def rnd(n,k):return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a);V=rnd(r,b);Q=[null(X[I[j]],p) for j in range(b)];XX=[X@v%p for v in Q]
    W={};pos={}
    for g in range(b):
        offsets=np.cumsum([0]+[q[j] for j in T[g]]);pos[g]={j:(offsets[h],offsets[h+1]) for h,j in enumerate(T[g])}
        for i in I[g]:
            rows=[]
            for j in T[g]:
                lo,hi=pos[g][j];row=np.zeros(offsets[-1],dtype=np.int64);row[lo:hi]=XX[j][i];rows.append(row)
            for l in I[g]:
                if l!=i:rows.append(np.concatenate([(int(V[l,j]-V[i,j])*XX[j][l])%p for j in T[g]]))
            W[i]=null(rows,p);assert W[i].shape[1]==x[g]
    for G,R,N,pools in proof:
        poolused={h:0 for h in range(b)}; alloc={j:{} for j in R}
        for g in G:
            pool=[]
            for h in range(b):
                k=pools.get((g,h),0)
                if k:
                    pool.extend(I[h][poolused[h]:poolused[h]+k]);poolused[h]+=k
            assert len(pool)==m[g]*x[g] and len(set(pool))==len(pool)
            # Round-robin: each right label receives exactly x_g slots and each edge cap is respected.
            seq=[(j,u) for j in R for u in range(flow.get((g,j),0))]
            assert len(seq)==len(pool)
            for k,((j,u),l) in enumerate(zip(seq,pool)):
                i=I[g][k%m[g]];alloc[j].setdefault(i,[]).append(l)
            for i in I[g]:
                stack=[]
                for j in R:
                    ids=alloc[j].get(i,[])
                    if ids:
                        lo,hi=pos[g][j];assert len(ids)<=q[j]-1
                        stack.extend((XX[j][ids]@W[i][lo:hi])%p)
                assert len(stack)==x[g] and rank(stack,p)==x[g]
        allids=[l for j in R for ids in alloc[j].values() for l in ids]
        assert len(allids)==len(set(allids))==sum(N.values())
        Z=rnd(r,c)
        for j in R:
            for i,ids in alloc[j].items():
                for l in ids:Z[l]=(Z[i]+rnd(1,m[j])[0]@Z[I[j]])%p
        comp=[]
        for j in R:
            z=Z@null(Z[I[j]],p)%p
            active=[i for g in range(b) if j in T[g] for i in I[g]]
            inactive=[i for g in range(b) if g!=j and j not in T[g] for i in I[g]]
            _,piv=rref(z[active],p);assert len(piv)==pj[j]
            basis=np.vstack((z[active],np.eye(s[j],dtype=np.int64)[[k for k in range(s[j]) if k not in piv]]))
            inv,_=rref(np.hstack((basis,np.eye(s[j],dtype=np.int64))),p);z=z@inv[:,s[j]:]%p
            for i,ids in alloc[j].items():
                e=np.zeros(s[j],dtype=np.int64);e[active.index(i)]=1
                assert all(np.array_equal(z[l],e) for l in ids)
            C=np.array([np.outer(XX[j][l],z[l,pj[j]:]).ravel() for l in inactive],dtype=np.int64).reshape(len(inactive),q[j]*(s[j]-pj[j]))
            rk=rank(C,p);assert rk==C.shape[1];comp.append((j,rk,N[j]))
        print('GF',p,'component',G,R,'pure rank',sum(N.values()),'complement (receiver,rank,pure rows)',comp,flush=True)
    # Independent check with unrestricted X,Z,v; zero edge weight only in limit.
    B,hh,ww,cd=build(a,b,c,m,T,p);assert cd==0 and hh==H and ww==[mg*xg for mg,xg in zip(m,x)]
    ranks=[]
    for ep in (0,1,2):
        J=np.vstack([np.hstack([(B[j,g]*(1 if flow.get((g,j),0) else ep))%p if (j,g) in B else np.zeros((hh[j],ww[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
        ranks.append(rank(J,p))
    assert ranks[0]==sum(ww) and max(ranks[1:])==sum(ww)
    print(f'GF {p} {a}x{b}x{c} r={r} residual {sum(hh)}x{sum(ww)} ranks={ranks}',flush=True)

if __name__=='__main__':
    cases=[ast.literal_eval(s[6:]) for s in Path(__file__).with_name('search.log').read_text().splitlines() if s.startswith('FOUND ')]
    for rec in cases:
        a,b,c,r,m,T,*_=rec
        assert not whole_capacity_possible(a,c,m,T) and solve(a,c,m,T) is None
        for p in (1009,1013):verify(rec,p)
    print('PASS',len(cases)*2,'full residual cases',flush=True)

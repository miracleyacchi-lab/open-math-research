"""Exact local specialized reserve witness for unequal receiver heights."""
import ast
from pathlib import Path
from random import Random
import numpy as np
from verify import rref, rank, null
from star_search import data

rec=ast.literal_eval(next(s.removeprefix('LOCAL ') for s in Path(__file__).with_name('unequal_local_probe.log').read_text().splitlines() if s.startswith('LOCAL ')))
a,b,c,r,m,T,g,R,N,x,H,pool=rec
q,s,pj,xx,HH=data(a,c,m,T);assert (xx,HH)==(x,H)
I=[];off=0
for mg in m:I.append(list(range(off,off+mg)));off+=mg
pool_labels=[i for h in range(b) if h!=g and h not in T[g] and all(j not in T[h] for j in R) for i in I[h]]
assert len(pool_labels)==pool and pool>=sum(N.values())
reserve={j:{} for j in R};off=0
for j in R:
    dj=N[j]//m[g]
    for i in I[g]:reserve[j][i]=pool_labels[off:off+dj];off+=dj
assert off==sum(N.values())
for p in (1009,1013):
    rng=Random(77123+p)
    def rnd(n,k):return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a);Z=rnd(r,c);V=rnd(m[g],len(T[g]))
    # Specialize actual reserve third factors using actual target-group z's.
    for j in R:
        for i,ids in reserve[j].items():
            for l in ids: Z[l]=(Z[i]+rnd(1,m[j])[0]@Z[I[j]])%p
    Q={j:null(X[I[j]],p) for j in T[g]};XX={j:X@Q[j]%p for j in T[g]}
    offsets=np.cumsum([0]+[q[j] for j in T[g]]);pos={j:(offsets[h],offsets[h+1]) for h,j in enumerate(T[g])}
    ev=[]
    for h,i in enumerate(I[g]):
        rows=[]
        for j in T[g]:
            lo,hi=pos[j];row=np.zeros(offsets[-1],dtype=np.int64);row[lo:hi]=XX[j][i];rows.append(row)
        for h2,l in enumerate(I[g]):
            if i!=l:rows.append(np.concatenate([(int(V[h2,j0]-V[h,j0])*XX[j][l])%p for j0,j in enumerate(T[g])]))
        W=null(rows,p);assert W.shape[1]==x[g]
        stack=[]
        for j in R:
            lo,hi=pos[j];stack.extend((XX[j][reserve[j][i]]@W[lo:hi])%p)
        rr=rank(stack,p);assert rr==x[g];ev.append(rr)
    for j in R:
        NZ=null(Z[I[j]],p);z=Z@NZ%p
        active=[i for h in range(b) if j in T[h] for i in I[h]]
        inactive=[i for h in range(b) if h!=j and j not in T[h] for i in I[h]]
        _,piv=rref(z[active],p);assert len(piv)==pj[j]
        B=np.vstack((z[active],np.eye(s[j],dtype=np.int64)[[k for k in range(s[j]) if k not in piv]]))
        inv,_=rref(np.hstack((B,np.eye(s[j],dtype=np.int64))),p);z=z@inv[:,s[j]:]%p
        for i,ids in reserve[j].items():
            e=np.zeros(s[j],dtype=np.int64);e[active.index(i)]=1
            assert all(np.array_equal(z[l],e) for l in ids)
        C=np.array([np.outer(XX[j][l],z[l,pj[j]:]).ravel() for l in inactive],dtype=np.int64)
        R0=rank(C,p);assert R0==q[j]*(s[j]-pj[j])
        print('GF',p,'receiver',j,'complement rank',R0,'/',C.shape[1],'pure rows',N[j],flush=True)
    print('GF',p,'all per-label stacked ranks',ev,'total',sum(ev),flush=True)

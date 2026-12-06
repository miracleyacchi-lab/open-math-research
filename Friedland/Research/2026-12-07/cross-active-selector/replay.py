"""Replay compact cross-active/shared-label certificates with exact finite-field arithmetic."""
import json, sys
from pathlib import Path
from random import Random
from collections import Counter
import numpy as np
old=Path(__file__).resolve().parent.parent/'component-reserve-flow'
if old.is_dir():sys.path.insert(0,str(old))
from verify import rref, rank, null
from residual import build
from search import certify, components
from star_search import data

def matching(left,adj,rng):
    right={};adj={l:list(adj[l]) for l in left}
    for v in adj.values():rng.shuffle(v)
    def aug(l,seen):
        for u in adj[l]:
            if u in seen:continue
            seen.add(u)
            if u not in right or aug(right[u],seen):right[u]=l;return True
        return False
    order=list(left);rng.shuffle(order);order.sort(key=lambda l:len(adj[l]))
    for l in order:aug(l,set())
    return {l:u for u,l in right.items()}

def check_case(case):
    a,b,c,r,m,T=[case[k] for k in ('a','b','c','r','m','T')]
    I=[];h=[]
    for g,mg in enumerate(m):I.append(list(range(len(h),len(h)+mg)));h += [g]*mg
    assert len(h)==r and r==(a*b*c+a+b+c-3)//(a+b+c-2)
    assert all(j not in T[j] and len(T[j])==len(set(T[j])) for j in range(b))
    q,s,pj,x,H=data(a,c,m,T);f={(g,j):v for g,j,v in case['flow']}
    assert min(q)>=1 and min(H)>=0 and all(p<=s0 for p,s0 in zip(pj,s))
    assert all(j in T[g] and 0<v<=m[g]*(q[j]-1) for (g,j),v in f.items())
    assert all(sum(f.get((g,j),0) for j in T[g])==m[g]*x[g] for g in range(b))
    assert all(sum(f.get((g,j),0) for g in range(b))<=H[j] for j in range(b))
    assert certify(a,c,m,T,f) is None
    comps=case['components'];assert { (tuple(G),tuple(R)) for G,R in components(f)}=={(tuple(d['G']),tuple(d['R'])) for d in comps}
    rng=Random(7122026);cross=saved=0
    for d in comps:
        G,R=d['G'],d['R'];alloc={l:(i,J) for l,i,*J in d['alloc']};assert len(alloc)==len(d['alloc'])
        assert all(h[l] not in G and h[l] not in R and h[l] not in T[h[i]] and len(J)==len(set(J)) and len(J)>0 and all(j in R and j not in T[h[l]] for j in J) for l,(i,J) in alloc.items())
        slots=Counter((i,j) for i,J in alloc.values() for j in J)
        assert all(h[i] in G and j in T[h[i]] and v<=q[j]-1 for (i,j),v in slots.items())
        assert all(sum(v for (ii,j),v in slots.items() if ii==i)==x[h[i]] for g in G for i in I[g])
        assert all(sum(v for (i,jj),v in slots.items() if h[i]==g and jj==j)==f.get((g,j),0) for g in G for j in R)
        saved+=sum(len(J)-1 for i,J in alloc.values());cross+=sum(any(k in T[h[l]] for k in R if k not in J) for l,(i,J) in alloc.items())
        S={l:([l] if l not in alloc else [alloc[l][0]]+(I[alloc[l][1][0]] if len(alloc[l][1])==1 else [])) for l in range(r)}
        assert all(not set(v)&set(alloc) for v in S.values())
        for k in R:
            A=[l for l,g in enumerate(h) if g==k or k in T[g]];P={l for l,(i,J) in alloc.items() if k in J};assert not set(A)&P
            B=[l for l in range(r) if l not in set(A)|P];V=q[k]*(c-len(A));assert V>=0
            for _ in range(32):
                ma=matching(A,S,rng)
                if len(ma)!=len(A):continue
                U=set(ma.values());adj={l:[(z,t) for z in S[l] if z not in U for t in range(q[k])] for l in B}
                mb=matching(B,adj,rng)
                if len(mb)>=V:break
            else:raise AssertionError(('selector failed',a,b,c,k))
    print('SELECTORS',a,b,c,r,'cross',cross,'saved',saved,flush=True)
    return a,b,c,r,m,T,I,h,q,s,pj,x,H,f,comps

def field(params,p,attempt):
    a,b,c,r,m,T,I,h,q,s,pj,x,H,f,comps=params
    rng=Random(2026120705+p+a*101+b+7919*attempt)
    def rnd(n,k):return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a);V=rnd(r,b);XX=[X@null(X[I[j]],p)%p for j in range(b)];W={};pos={}
    for g in range(b):
        offsets=np.cumsum([0]+[q[j] for j in T[g]]);pos[g]={j:(offsets[u],offsets[u+1]) for u,j in enumerate(T[g])}
        for i in I[g]:
            rows=[]
            for j in T[g]:
                lo,hi=pos[g][j];row=np.zeros(offsets[-1],dtype=np.int64);row[lo:hi]=XX[j][i];rows.append(row)
            for l in I[g]:
                if l!=i:rows.append(np.concatenate([(int(V[l,j]-V[i,j])*XX[j][l])%p for j in T[g]]))
            W[i]=null(rows,p);assert W[i].shape[1]==x[g]
    for d in comps:
        G,R=d['G'],d['R'];alloc={l:(i,J) for l,i,*J in d['alloc']}
        for g in G:
            for i in I[g]:
                rows=[]
                for j in R:
                    ids=[l for l,(ii,J) in alloc.items() if ii==i and j in J]
                    if ids:
                        lo,hi=pos[g][j];rows.extend(XX[j][ids]@W[i][lo:hi]%p)
                assert len(rows)==x[g] and rank(rows,p)==x[g]
        Z=rnd(r,c)
        for l,(i,J) in alloc.items():
            Z[l]=Z[i]
            if len(J)==1:Z[l]=(Z[l]+rnd(1,m[J[0]])[0]@Z[I[J[0]]])%p
        for j in R:
            z=Z@null(Z[I[j]],p)%p;assert z.shape[1]==s[j]
            act=[i for g in range(b) if j in T[g] for i in I[g]]
            ina=[i for g in range(b) if g!=j and j not in T[g] for i in I[g]]
            _,pv=rref(z[act],p);assert len(pv)==pj[j]
            basis=np.vstack((z[act],np.eye(s[j],dtype=np.int64)[[k for k in range(s[j]) if k not in pv]]))
            inv,_=rref(np.hstack((basis,np.eye(s[j],dtype=np.int64))),p);z=z@inv[:,s[j]:]%p
            for l,(i,J) in alloc.items():
                if j in J:
                    e=np.zeros(s[j],dtype=np.int64);e[act.index(i)]=1;assert np.array_equal(z[l],e)
            C=np.array([np.outer(XX[j][l],z[l,pj[j]:]).ravel() for l in ina],dtype=np.int64).reshape(len(ina),q[j]*(s[j]-pj[j]))
            assert rank(C,p)==C.shape[1]
    B,hh,ww,cd=build(a,b,c,m,T,p,attempt);assert cd==0 and hh==H and ww==[mg*xg for mg,xg in zip(m,x)]
    ranks=[]
    for ep in (0,1,2):
        J=np.vstack([np.hstack([(B[j,g]*(1 if f.get((g,j),0) else ep))%p if (j,g) in B else np.zeros((hh[j],ww[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
        ranks.append(rank(J,p))
    assert ranks[0]==sum(ww) and max(ranks[1:])==sum(ww)
    print('FIELD',a,b,c,p,'residual',sum(hh),sum(ww),'ranks',ranks,'attempt',attempt,flush=True)

if __name__=='__main__':
    for case in json.loads(Path(__file__).with_name('cases.json').read_text()):
        params=check_case(case)
        for p in (1009,1013):
            for attempt in range(8):
                try:field(params,p,attempt);break
                except AssertionError as e:print('RETRY',params[:4],p,attempt,repr(e),flush=True)
            else:raise AssertionError('all retries failed')
    print('PASS all 4 selector and 8 field cases',flush=True)

"""Literal control for cross-right-label reuse; deliberately not expected rank."""
import numpy as np
from random import Random
from replay import matching, data, null, rank, rref, build

def groups(m):
    I=[];h=[]
    for g,n in enumerate(m):I.append(list(range(len(h),len(h)+n)));h += [g]*n
    return I,h

def classmap(r,alloc):
    p=list(range(r))
    def root(i):
        while p[i]!=i:i=p[i]
        return i
    for pairs in alloc.values():
        for i,j in pairs[1:]:p[root(i)]=root(pairs[0][0])
    return [root(i) for i in range(r)]

def selector(a,c,m,T,G,R,alloc,rng):
    I,h=groups(m);r=len(h);q=[a-i for i in m];C=classmap(r,alloc)
    S={l:[C[l]] for l in range(r) if l not in alloc}
    for l,pairs in alloc.items():
        i0=pairs[0][0];J=[j for i,j in pairs]
        assert len(J)==len(set(J)) and all(C[i]==C[i0] for i,j in pairs)
        S[l]=sorted({C[i0]}|set.intersection(*[{C[u] for u in I[j]} for j in J]))
    for k in R:
        A=[l for l,g in enumerate(h) if g==k or k in T[g]];P={l for l,pairs in alloc.items() if any(j==k for i,j in pairs)}
        assert not set(A)&P;B=[l for l in range(r) if l not in set(A)|P];V=q[k]*(c-len(A))
        for _ in range(5):
            ma=matching(A,S,rng)
            if len(ma)!=len(A):continue
            U=set(ma.values());adj={l:[(z,t) for z in S[l] if z not in U for t in range(q[k])] for l in B}
            mb=matching(B,adj,rng)
            if len(mb)>=V:break
        else:return False
    return True
from collections import Counter

a,b,c=5,12,7;m=[2]*b;r=sum(m);T=[[3],[4],[3,4]]+[[] for _ in range(b-3)];G=[0,1,2];R=[3,4]
f={(0,3):2,(1,4):2,(2,3):3,(2,4):3}
alloc={10:((0,3),(2,4)),11:((1,3),(3,4)),12:((4,3),(4,4)),13:((4,3),),14:((5,3),(5,4)),15:((5,4),)}
I,h=groups(m);q,s,pj,x,H=data(a,c,m,T);C=classmap(r,alloc)
assert all(H0>=0 for H0 in H)
assert all(sum(f.get((g,j),0) for j in T[g])==m[g]*x[g] for g in range(b))
assert all(sum(f.get((g,j),0) for g in range(b))<=H[j] for j in range(b))
slots=Counter((i,j) for pairs in alloc.values() for i,j in pairs)
assert all(sum(v for (ii,j),v in slots.items() if ii==i)==x[h[i]] for g in G for i in I[g])
assert all(sum(v for (i,jj),v in slots.items() if h[i]==g and jj==j)==f.get((g,j),0) for g in G for j in R)
assert selector(a,c,m,T,G,R,alloc,Random(71207))
print('FORMAT',a,b,c,'used',r,'expected',(a*b*c+a+b+c-3)//(a+b+c-2),'slots',sum(slots.values()),'physical',len(alloc),'active distinct class match PASS',flush=True)
for p in (1009,1013):
    rng=Random(7122026+p)
    def rnd(n,k):return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a);v=rnd(r,b);XX=[X@null(X[I[j]],p)%p for j in range(b)]
    Z0=rnd(r,c);Z=Z0[C].copy()
    for l,pairs in alloc.items():
        i,j=pairs[0];Z[l]=Z[i]
        if len(pairs)==1:Z[l]=(Z[l]+rnd(1,m[j])[0]@Z[I[j]])%p
    for g in G:
        off=np.cumsum([0]+[q[j] for j in T[g]])
        for i in I[g]:
            rows=[]
            for k,j in enumerate(T[g]):
                row=np.zeros(off[-1],dtype=np.int64);row[off[k]:off[k+1]]=XX[j][i];rows.append(row)
            for l in I[g]:
                if l!=i:rows.append(np.concatenate([(int(v[l,j]-v[i,j])*XX[j][l])%p for j in T[g]]))
            N=null(rows,p);assert N.shape[1]==x[g];rows=[]
            for k,j in enumerate(T[g]):
                ids=[l for l,pairs in alloc.items() if (i,j) in pairs]
                if ids:rows.extend(XX[j][ids]@N[off[k]:off[k+1]]%p)
            assert len(rows)==x[g] and rank(rows,p)==x[g]
    for j in R:
        z=Z@null(Z[I[j]],p)%p;act=[i for g in range(b) if j in T[g] for i in I[g]];ina=[i for g in range(b) if g!=j and j not in T[g] for i in I[g]]
        _,pv=rref(z[act],p);assert len(pv)==pj[j]
        basis=np.vstack((z[act],np.eye(s[j],dtype=np.int64)[[k for k in range(s[j]) if k not in pv]]))
        inv,_=rref(np.hstack((basis,np.eye(s[j],dtype=np.int64))),p);z=z@inv[:,s[j]:]%p
        for l,pairs in alloc.items():
            for i,jj in pairs:
                if jj==j:
                    e=np.zeros(s[j],dtype=np.int64);e[act.index(i)]=1;assert np.array_equal(z[l],e)
        M=np.array([np.outer(XX[j][l],z[l,pj[j]:]).ravel() for l in ina],dtype=np.int64);assert rank(M,p)==q[j]*(s[j]-pj[j]);print('GF',p,'receiver',j,'active',pj[j],'complement',rank(M,p),flush=True)
    B,hh,ww,cd=build(a,b,c,m,T,p);assert not cd
    J=np.vstack([np.hstack([B[j,g] if (g,j) in f else np.zeros((hh[j],ww[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
    assert rank(J,p)==sum(ww)==10;print('GF',p,'pure and residual rank',rank(J,p),flush=True)
print('PASS two exact class controls; no expected-r claim')

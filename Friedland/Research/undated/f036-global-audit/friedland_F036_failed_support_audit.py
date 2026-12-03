#!/usr/bin/env python3
"""Audit the two F035 failing first-order shapes with all axis orientations and generic z.
Finite tests, not proof of intrinsic failure or of the conjecture.
"""
import numpy as np
from friedland_global_support_probe import balanced,switch
from friedland_F036_complement_global import rankmod,nullspace

def test(a,b,c,p,mode):
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    rng=np.random.default_rng(6036+a*10000+b*100+c+p)
    iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    S0=balanced(a,b,r);results=[]
    for attempt in range(3):
        S=S0 if not attempt else switch(S0,rng,20*r*attempt)
        row=[[t for t,(i,j) in enumerate(S) if i==u] for u in range(a)]
        col=[[t for t,(i,j) in enumerate(S) if j==v] for v in range(b)]
        ix=set(S)
        for ztry in range(1,21):
            z=np.array([[pow(t+1,h,p) for h in range(c)] for t in range(r)],dtype=np.int64) if mode=='curve' else rng.integers(0,p,size=(r,c),dtype=np.int64)
            N={};offsets={};D=0; good=True
            for i in range(a):
                for j in range(b):
                    if (i,j) not in ix:
                        K=nullspace(z[row[i]+col[j]],p)
                        if K.shape[1]!=max(0,c-len(row[i])-len(col[j])):good=False;break
                        N[i,j]=K;offsets[i,j]=D;D+=K.shape[1]
                if not good:break
            if good:break
        else:raise AssertionError('general-position incident labels not found')
        E=sum(len(x)*(len(x)-1) for x in row+col)
        P=rng.integers(0,p,size=(r,a),dtype=np.int64);Q=rng.integers(0,p,size=(r,b),dtype=np.int64)
        M=np.zeros((E,D),dtype=np.int64);e=0
        for s,(i,j) in enumerate(S):
            for t in row[i]:
                if t==s:continue
                for l in range(a):
                    if (l,j) in N:
                        K=N[l,j];o=offsets[l,j];M[e,o:o+K.shape[1]]=(P[t,l]-P[s,l])*(z[t]@K)%p
                e+=1
            for t in col[j]:
                if t==s:continue
                for k in range(b):
                    if (i,k) in N:
                        K=N[i,k];o=offsets[i,k];M[e,o:o+K.shape[1]]=(Q[t,k]-Q[s,k])*(z[t]@K)%p
                e+=1
        assert e==E
        got=rankmod(M,p,iv);results.append((D,E,got,ztry))
    print(f'FIRST_ORDER_AUDIT {a}x{b}x{c} r={r} p={p} z={mode} (residual,equations,rank,z_attempt)={results}',flush=True)

if __name__=='__main__':
    for a,b,c in [(5,15,35),(5,35,15),(15,35,5),(6,18,49),(6,49,18),(18,49,6)]:
        for mode in ['curve','random']:
            test(a,b,c,1009,mode)

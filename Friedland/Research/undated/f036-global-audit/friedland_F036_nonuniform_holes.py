#!/usr/bin/env python3
"""Nonuniform complement-hole theorem, exact integer label audits and mod-p residual checks.
No local subproblem assumptions. Requires numpy, numba and companion F036 script.
"""
import numpy as np
from itertools import product
from collections import defaultdict
from friedland_F036_complement_global import rankmod,rank_independent,nullspace


def instance(shapes):
    A=[x[0] for x in shapes];B=[x[1] for x in shapes];k=len(shapes)
    aa=np.cumsum([0]+A).tolist();bb=np.cumsum([0]+B).tolist();a,b=aa[-1],bb[-1]
    S=[(i,j) for g in range(k) for i in range(aa[g],aa[g+1]) for h in range(k) if g!=h for j in range(bb[h],bb[h+1])]
    ix={cell:t for t,cell in enumerate(S)}
    row=[[t for t,(i,j) in enumerate(S) if i==ii] for ii in range(a)]
    col=[[t for t,(i,j) in enumerate(S) if j==jj] for jj in range(b)]
    return a,b,aa,bb,S,ix,row,col


def maps_for(g,shapes,aa,bb,require_general=True):
    A,B=shapes[g];F={};G={};groups=defaultdict(list)
    for h,shape in enumerate(shapes):
        if h!=g:groups[shape].append(h)
    for (U,V),hs in groups.items():
        if (U,V)==(A,B):shifts=[(0,0)]*len(hs)
        elif len(hs)%(A*B)==0:shifts=list(product(range(A),range(B)))*(len(hs)//(A*B))
        elif not require_general and U%A==0 and (len(hs)*V)%B==0:shifts=[(0,(v*V)%B) for v in range(len(hs))]
        elif not require_general and V%B==0 and (len(hs)*U)%A==0:shifts=[((v*U)%A,0) for v in range(len(hs))]
        else:raise AssertionError(('no balanced maps',g,(U,V),len(hs)))
        for h,(alpha,beta) in zip(hs,shifts):
            for i in range(U):F[aa[h]+i]=(alpha+i)%A
            for j in range(V):G[bb[h]+j]=(beta+j)%B
    return F,G


def audit(shapes,require_general=True):
    a,b,aa,bb,S,ix,row,col=instance(shapes);r=len(S);count=[];bound=[];maps=[]
    for g,(A,B) in enumerate(shapes):
        F,G=maps_for(g,shapes,aa,bb,require_general);maps.append((F,G))
        rr=[sum(len(row[u])-1 for u in F if F[u]==i) for i in range(A)]
        cc=[sum(len(col[v])-1 for v in G if G[v]==j) for j in range(B)]
        mm=np.zeros((A,B),dtype=np.int64)
        for u,v in S:
            if u in F and v in G:mm[F[u],G[v]]+=1
        base=a+b-A-B
        vals=[base+rr[i]+cc[j]-int(mm[i,j])+int(mm[(i-1)%A,(j-1)%B]) for i,j in product(range(A),range(B))]
        assert max(vals)==min(vals), (g, vals)
        assert (vals[0]-2)*A*B==(r-a)*B+(r-b)*A
        assert vals[0]<=r
        count+=vals;bound.append(vals[0])
        if r<=1000:
            for i,j in product(range(A),range(B)):
                ii,jj=aa[g]+i,bb[g]+j
                base_set=set(row[ii]+col[jj]);ps={t for t,(u,v) in enumerate(S) if u in F and F[u]==i and v!=jj};qs={t for t,(u,v) in enumerate(S) if v in G and G[v]==j and u!=ii}
                extra={t for t,(u,v) in enumerate(S) if u in F and v in G and F[u]==(i-1)%A and G[v]==(j-1)%B}
                assert not base_set&(ps|qs|extra) and not extra&(ps|qs)
                assert len(base_set|ps|qs|extra)==vals[i*B+j]
    c=min(count);slack=r*(a+b+c-2)-a*b*c
    expected=(a*b*c+a+b+c-3)//(a+b+c-2)
    print(f'NONUNIFORM_COUNT {a}x{b}x{c} r={r} expected={expected} slack={slack} hole_bounds={sorted(set(bound))} shapes={dict((s,shapes.count(s)) for s in set(shapes))}',flush=True)
    return a,b,aa,bb,S,ix,row,col,c,maps


def residual_check(shapes,p=1009,require_general=True):
    a,b,aa,bb,S,ix,row,col,c,maps=audit(shapes,require_general);r=len(S);assert p>r
    z=np.array([[pow(t+1,h,p) for h in range(c)] for t in range(r)],dtype=np.int64)
    iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64);rng=np.random.default_rng(3226+a*100+b)
    for g,((A,B),(F,G)) in enumerate(zip(shapes,maps)):
        N={};w=c-(a+b-A-B);assert w>0
        for i,j in product(range(A),range(B)):
            base=z[row[aa[g]+i]+col[bb[g]+j]];N[i,j]=nullspace(base,p);assert N[i,j].shape==(c,w) and not np.any(base@N[i,j]%p)
        # This hole's source coefficients are independent of other holes.
        for attempt in range(1,20):
            P=np.zeros((r,A),dtype=np.int64);Q=np.zeros((r,B),dtype=np.int64);u=rng.integers(0,p,size=r,dtype=np.int64);v=rng.integers(0,p,size=r,dtype=np.int64)
            for t,(i,j) in enumerate(S):
                if i in F:
                    ii=F[i];P[t,ii]=t+1
                    if bb[g]<=j<bb[g+1]:P[t,(ii+1)%A]=u[t]
                if j in G:
                    jj=G[j];Q[t,jj]=t+1
                    if aa[g]<=i<aa[g+1]:Q[t,(jj+1)%B]=v[t]
            # Check all four-equation coefficients, with integer denominators cleared.
            ok=True
            for t,(i,j) in enumerate(S):
                if i not in F or j not in G:continue
                ii,jj=F[i],G[j];s=ix[i,bb[g]+jj];s2=ix[i,bb[g]+(jj+1)%B];q=ix[aa[g]+ii,j];q2=ix[aa[g]+(ii+1)%A,j]
                coef=(int(u[s])*int(v[q2])*(t-q)*(t-s2)-int(v[q])*int(u[s2])*(t-s)*(t-q2))%p
                if coef==0:ok=False;break
            if not ok:continue
            eq=[]
            for s,(i,j) in enumerate(S):
                if bb[g]<=j<bb[g+1]:
                    jj=j-bb[g]
                    for t in row[i]:
                        if t==s:continue
                        line=np.zeros(A*B*w,dtype=np.int64)
                        for ii in range(A):
                            off=(ii*B+jj)*w;line[off:off+w]=(P[t,ii]-P[s,ii])*(z[t]@N[ii,jj])%p
                        eq.append(line)
                if aa[g]<=i<aa[g+1]:
                    ii=i-aa[g]
                    for t in col[j]:
                        if t==s:continue
                        line=np.zeros(A*B*w,dtype=np.int64)
                        for jj in range(B):
                            off=(ii*B+jj)*w;line[off:off+w]=(Q[t,jj]-Q[s,jj])*(z[t]@N[ii,jj])%p
                        eq.append(line)
            M=np.array(eq,dtype=np.int64);rk=rankmod(M,p,iv)
            if rk==A*B*w:break
        else:raise AssertionError(('no residual witness',g))
        assert rank_independent(M,p)==rk
        print(f'  NONUNIFORM_RESIDUAL g={g} hole={A}x{B} shape={M.shape} rank={rk} GF({p}) attempt={attempt}',flush=True)

if __name__=='__main__':
    # Nonuniform groups balanced by pairing the groups in the short direction.
    residual_check([(2,4)]*2+[(4,2)]*2,1009,require_general=False)
    # All general cyclic shift pairs; combinatorial label-count audits only.
    for t in [1,2,3,5,10]:
        a,b,aa,bb,S,ix,row,col,c,maps=audit([(2,3)]*(6*t)+[(3,2)]*(6*t+6))
        assert a==30*t+18 and b==30*t+12 and c==750*t*t+665*t+139
        r=900*t*t+828*t+180;assert r==len(S)==(a*b*c+a+b+c-3)//(a+b+c-2)
        assert max(a,b)<=c<=(a-1)*(b-1)
    print('ALL_NONUNIFORM_CHECKS_PASSED (finite checks only)',flush=True)

#!/usr/bin/env python3
"""Exact arithmetic certificate for a uniform Friedland rank-B band.
For odd n >=3, a=b=n+1, c=n^2-(n+1)/2, r=n^2.
Finite tests are independent checks of a symbolic all-n argument.
Python stdlib for combinatorial/dual validation; optional numpy for full tangent.
"""
import argparse, json, time

def forest_groups(n):
    assert n>=3 and n%2==1
    k=(n-1)//2
    match=lambda t:[(i,(i+t)%n) for i in range(n)]
    groups=[]
    removed=[]
    for h in range(k):
        special=(0,2*h)
        gg=[edge for edge in match(2*h)+match(2*h+1) if edge!=special]
        assert len(gg)==2*n-1
        groups.append(gg)
        removed.append(special)
    groups.append(match(2*k)+removed)
    return groups

def is_forest(n, edges):
    parent=list(range(2*n))
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    for i,j in edges:
        a,b=find(i),find(n+j)
        if a==b:return False
        parent[a]=b
    return True

def factors(n):
    theta=n+1
    a=n+1;groups=forest_groups(n)
    c=sum(len(g)-1 for g in groups)
    assert c==n*n-(n+1)//2
    facts=[];groups_z=[];offset=0
    for group in groups:
        m=len(group)
        for idx,(i,j) in enumerate(group):
            alpha=j+1+theta*(i==j)
            beta=i+1+theta*(i==j)
            x=[0]*a;x[0]=alpha;x[i+1]=1
            y=[0]*a;y[0]=beta;y[j+1]=1
            z=[0]*c
            if idx<m-1: z[offset+idx]=1
            else:
                for q in range(m-1):z[offset+q]=1
            facts.append((x,y,z))
            groups_z.append((i,j,offset,m,idx))
        offset+=m-1
    assert len(facts)==n*n and offset==c
    return facts,groups,groups_z

def row_rank_mod(A,p):
    """Pure integer (no approximate rank) in-place GF(p) elimination."""
    if not A:return 0
    rows=[list(r) for r in A];nr=len(rows);nc=len(rows[0]);rank=0
    for col in range(nc):
        q=next((j for j in range(rank,nr) if rows[j][col]%p),None)
        if q is None:continue
        rows[q],rows[rank]=rows[rank],rows[q]
        inv=pow(int(rows[rank][col]%p),-1,p)
        for j in range(rank+1,nr):
            v=rows[j][col]%p*inv%p
            if v:
                for k in range(col+1,nc):rows[j][k]=(rows[j][k]-v*rows[rank][k])%p
                rows[j][col]=0
        rank+=1
        if rank==nr:break
    return rank

def normal_vector(n,i,j):
    """Coordinates B00,B0l,Bk0 of tangent annihilator of marked (i,j)."""
    theta=n+1
    return [1]+[-(i0+1+theta*(i==i0)) for i0 in range(n)]+[-(j0+1+theta*(j==j0)) for j0 in range(n)]

def audit(n,p):
    facts,groups,_=factors(n);c=n*n-(n+1)//2
    assert sorted(sum(groups,[]))==[(i,j) for i in range(n) for j in range(n)]
    assert all(is_forest(n,group) for group in groups)
    assert all(len(group)<=2*n+1 for group in groups)
    for gid,group in enumerate(groups):
        normals=[normal_vector(n,i,j) for i,j in group]
        k=row_rank_mod(normals,p)
        assert k==len(group),(n,gid,k,len(group))
    assert all(all(0<=v<=2*n+1 for v in x+y+z) for x,y,z in facts)
    return dict(n=n,a=n+1,b=n+1,c=c,r=n*n,p=p,groups=[len(g) for g in groups],forest_normals_full_rank=True,coords_max=max(max(x+y+z) for x,y,z in facts))

def tangent_rank_numpy(n,p):
    import numpy as np
    facts,groups,_=factors(n)
    a=n+1;c=n*n-(n+1)//2; r=n*n
    cols=r*(2*a+c);num=a*a*c
    M=np.zeros((num,cols),dtype=np.int32)
    for t,(x,y,z) in enumerate(facts):
        o=t*(2*a+c)
        X=np.array(x,dtype=np.int32);Y=np.array(y,dtype=np.int32);Z=np.array(z,dtype=np.int32)
        # M[(i,j,k), column] for every derivative of each factor.
        for k in np.flatnonzero(Z):
            for j in np.flatnonzero(Y):
                M[(np.arange(a)*a+j)*c+k,o+np.arange(a)]=Y[j]*Z[k]
            for i in np.flatnonzero(X):
                M[(i*a+np.arange(a))*c+k,o+a+np.arange(a)]=X[i]*Z[k]
        for i in np.flatnonzero(X):
            for j in np.flatnonzero(Y):
                M[(i*a+j)*c+np.arange(c),o+2*a+np.arange(c)]=X[i]*Y[j]
    assert M.shape==(num,cols)
    rank=0
    for col in range(cols):
        if rank==num:break
        positions=np.flatnonzero(M[rank:,col])
        if len(positions)==0:continue
        row=rank+int(positions[0]); M[[rank,row]]=M[[row,rank]]
        inv=pow(int(M[rank,col]),-1,p)
        if inv!=1:M[rank,col:]=M[rank,col:]*inv%p
        pivot_slice=M[rank,col:].copy()
        # eliminate in dense batch (max int32: < p*p + p*p for p<1000).
        mul=M[rank+1:,col].copy()
        nz=np.flatnonzero(mul)
        if len(nz):
            ix=nz+rank+1
            M[ix,col:]=(M[ix,col:]-mul[nz,None]*pivot_slice)%p
        rank+=1
    return dict(n=n,rows=num,columns=cols,rank=rank,full=(rank==num))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=25);ap.add_argument('--full',action='store_true');ap.add_argument('--p',type=int,default=101)
    args=ap.parse_args();results=[];started=time.time()
    for n in range(3,args.max_n+1,2):
        z=audit(n,args.p);results.append(z)
        print('FOREST_NORMALS_EXACT',json.dumps(z,ensure_ascii=False),flush=True)
    if args.full:
        for n in [3,5]:
            if n<=args.max_n:
                z=tangent_rank_numpy(n,args.p)
                assert z['full'],z
                print('ORIGINAL_TANGENT_MATRIX_EXACT',json.dumps(z),flush=True)
    print('CERTIFICATE_AUDIT_PASSED',len(results),'elapsed_seconds',round(time.time()-started,2),flush=True)
if __name__=='__main__':main()

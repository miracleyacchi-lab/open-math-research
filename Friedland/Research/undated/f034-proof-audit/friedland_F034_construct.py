#!/usr/bin/env python3
"""F034: exact combinatorial first-order certificates, no floating point.
Requires networkx. Optional direct modular evaluation audit requires numpy.
All-size mathematical proof is in FRIEDLAND_F034_THEOREMS.md.
"""
import argparse, math, json
from itertools import product
import networkx as nx

def balanced(M,k):
    if not k: return [0]*(2*M)
    g=math.gcd(M,k); L=M//g; p=k//g
    H=[]
    for j in range(2*g):
        t=1 if L%2==0 and j%2 else 0
        H.extend(((i+1)*p+t)//L-(i*p+t)//L for i in range(L))
    assert sum(H[::2])==sum(H[1::2])==k
    P=[0]
    for h in H:P.append(P[-1]+k-M*h)
    assert P[-1]==0 and max(P)-min(P)<=M
    return H

def matching(rows,cols,excluded):
    g=nx.Graph(); A=[('r',i) for i in rows]; B=[('c',j) for j in cols]
    g.add_nodes_from(A,bipartite=0);g.add_nodes_from(B,bipartite=1)
    for i in rows:
        for j in cols:
            if (i,j) not in excluded:g.add_edge(('r',i),('c',j))
    z=nx.algorithms.bipartite.maximum_matching(g,top_nodes=A)
    assert all(i in z for i in A)
    return {(i,z['r',i][1]) for i in rows}

def core_graph(n,M,upper):
    N=M*(M-1); R=((n-2)*N+(n-1 if upper else 0))//n;L=N-R;d,k=divmod(L,M)
    if M<8:
        E={(i,(i+j)%M) for i in range(M) for j in range(1,d+1)}
        E|={(i,(i+d+1)%M) for i in range(M) if ((i+1)*k)//M>i*k//M}
        return E,R
    H=balanced(M,k)
    E={(i,i) for i in range(M)}|{((i+1)%M,i) for i in range(M)}
    A=[i for i in range(M) if H[2*i]];B=[i for i in range(M) if H[2*i+1]]
    if k:E|=matching(A,B,E)
    if d==3:E|=matching(range(M),range(M),E)
    else:assert d==2
    diag=matching(range(M),range(M),E)
    relabel={j:i for i,j in diag}
    E={(i,relabel[j]) for i,j in E}
    assert all(i!=j for i,j in E) and len(E)==L
    return E,R

def cross_graph(n,M):
    E=set();j=0
    for i in range(n):
        w=((i+1)*M)//n-i*M//n
        for _ in range(w):E|={(i,j),((i+1)%n,j)};j+=1
    assert j==M and len(E)==2*M
    return E,M*(n-2)

def certificate(n,M,kind,upper=True):
    if kind=='C':a=b=M; missing,R=core_graph(n,M,upper); allcells={(i,j) for i,j in product(range(a),range(b)) if i!=j};offset=0
    else:a=n;b=M;missing,R=cross_graph(n,M);allcells=set(product(range(a),range(b)));offset=a
    selected=allcells-missing
    assert len(selected)==R
    g=nx.DiGraph();S='S';T='T';g.add_nodes_from([S,T])
    for i,j in sorted(selected):
        for p in (('v',i,j),('h',i,j)):g.add_edge(S,p,capacity=1)
    for i,j in sorted(missing):
        edge=('e',i,j);g.add_edge(edge,T,capacity=n-2)
        for l in range(a):
            if (l,j) in selected:
                pair=('p',i,j,l);g.add_edge(('v',l,j),pair,capacity=1);g.add_edge(pair,edge,capacity=1)
        for k in range(b):
            if (i,k) in selected:
                pair=('p',i,j,k+offset);g.add_edge(('h',i,k),pair,capacity=1);g.add_edge(pair,edge,capacity=1)
    val,f=nx.maximum_flow(g,S,T,flow_func=nx.algorithms.flow.preflow_push)
    assert val==min(2*R,len(missing)*(n-2)),(n,M,kind,upper,val,R,len(missing))
    targets={};seen={e:set() for e in missing}
    for i,j in sorted(selected):
        for mode in ('v','h'):
            p=(mode,i,j)
            for pair,v in f[p].items():
                if not v:continue
                _,k,l,z=pair
                assert (k,l) in missing and z not in seen[k,l] and z not in (k,l+offset)
                assert (mode=='v' and l==j and z==i) or (mode=='h' and k==i and z==j+offset)
                seen[k,l].add(z);targets[mode,i,j]=(k,l)
    if upper:assert all(len(s)==n-2 for s in seen.values())
    else:assert len(targets)==2*R and all(len(s)<=n-2 for s in seen.values())
    return sorted(selected),sorted(missing),targets

def audit(n,M,kind,upper=True,p=1009,eps=2):
    import numpy as np
    selected,missing,t=certificate(n,M,kind,upper)
    a=M if kind=='C' else n;offset=0 if kind=='C' else n
    cells=sorted(selected+missing);ind={v:i for i,v in enumerate(cells)}; B={}
    for i,j in cells:
        x,y=i+1,j+offset+1;assert x!=y
        rows=[]
        for k in range(2,n):
            beta=(pow(x,k,p)-pow(y,k,p))*pow(y-x,-1,p)%p
            alpha=(-pow(x,k,p)-beta*x)%p
            z=[0]*n;z[0]=alpha;z[1]=beta;z[k]=1;rows.append(z)
        B[i,j]=np.array(rows,dtype=np.int64).T
    rows=[]
    for i,j in selected:
        rr=np.zeros((n,len(cells)*(n-2)),dtype=np.int64)
        I,J=t.get(('v',i,j),(i,j))[0],t.get(('h',i,j),(i,j))[1]
        xx=[(i,1)]+([(I,eps)] if I!=i else []);yy=[(j,1)]+([(J,eps)] if J!=j else [])
        for k,u in xx:
            for l,v in yy:
                if (k,l) in ind:
                    h=ind[k,l]*(n-2);rr[:,h:h+n-2]+=u*v*B[k,l]
        rows.append(rr%p)
    A=np.concatenate(rows,axis=0);rank=0
    for j in range(A.shape[1]):
        if rank==A.shape[0]:break
        nz=np.flatnonzero(A[rank:,j])
        if not len(nz):continue
        k=rank+int(nz[0]);A[[k,rank]]=A[[rank,k]]
        A[rank,j:]=A[rank,j:]*pow(int(A[rank,j]),-1,p)%p
        nz=np.flatnonzero(A[rank+1:,j])+rank+1
        A[nz,j:]=(A[nz,j:]-A[nz,j,None]*A[rank,j:])%p
        rank+=1
    return rank,min(A.shape),A.shape

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=12);ap.add_argument('--rank-max-n',type=int,default=6);args=ap.parse_args()
    cnt=0;small=[]
    for n in range(3,args.max_n+1):
        for M in range(n,2*n):
            certificate(n,M,'X');cnt+=1
            if M>n:
                for upper in (True,False):
                    sel,mis,t=certificate(n,M,'C',upper);cnt+=1
                    if M<8:
                        small.append(dict(n=n,M=M,upper=upper,selected=sel,missing=mis,targets=[[v,i,j,*t[v,i,j]] for v,i,j in sorted(t)]))
        print(f'FLOW n={n} verified',flush=True)
    print(f'ALL_{cnt}_FLOW_CERTIFICATES',flush=True)
    with open('F034_small_core_flow_certificates.json','w') as f:json.dump(small,f,indent=2)
    cnt=0
    for n in range(3,args.rank_max_n+1):
        for M in range(n,2*n):
            for kind,upper in [('X',True)]+([('C',True),('C',False)] if M>n else []):
                for eps in range(1,6):
                    rank,want,shape=audit(n,M,kind,upper,eps=eps)
                    if rank==want:break
                assert rank==want,(n,M,kind,upper,rank,want)
                cnt+=1
                print(f'GF1009 n={n} M={M} {kind} upper={upper} {shape} rank={rank}/{want} eps={eps}',flush=True)
    print(f'ALL_{cnt}_DIRECT_EVALUATION_CHECKS_PASS',flush=True)

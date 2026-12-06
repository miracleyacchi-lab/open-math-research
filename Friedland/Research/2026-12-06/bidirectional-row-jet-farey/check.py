"""Exact finite-field audits for supercritical mixed row jets.
Imports previous mixed-rectangle-row-jet/check.py; local alternate directory allowed.
"""
import numpy as np
import networkx as nx
from collections import Counter
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
prev=root/'mixed-rectangle-row-jet'
if not prev.exists():prev=root/'friedland_mixed_jet'
sys.path.insert(0,str(prev))
# Load by path to avoid self-import of check.py.
import importlib.util
spec=importlib.util.spec_from_file_location('mixed_previous',prev/'check.py')
mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)
rank,null=mod.rank,mod.null

def compressed(X,Y,Z,p):
    r,u=X.shape;v=Y.shape[1];m,k=Z.shape;l=m+k;S=u+v-2;d=u*v-S-r
    H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
    if H.shape[1]!=S+d:return None
    K=[];Q=[]
    for i in range(l):
        idx=list(range(i*v,(i+1)*v))+list(range(i,u*v,v));A=H[idx,:]
        K.append(null(A,p));Q.append(A)
    M=np.vstack([np.hstack([Z[h,a]*(Q[m+a]@K[h]%p)%p for h in range(m)]) for a in range(k)])
    rr=rank(M,p);return rr,sum(B.shape[1] for B in K[:m])-rr,all(B.shape[1]==d for B in K)

def random_certificate(m,k,u,v,d,p,rng):
    l=m+k;r=u*v-(u+v-2)-d
    assert r>=l
    X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));X[:l]=np.eye(u,dtype=np.int64)[:l];Y[:l]=np.eye(v,dtype=np.int64)[:l]
    Z=rng.integers(0,p,(m,k))
    z=compressed(X,Y,Z,p)
    return z is not None and z[2] and z[0]==min(m*d,k*(u+v-2))

def flow(m,k,a,b):
    l=m+k;assert l>=11 and 0<=a<=b and a+b<m
    u,v=l+a,l+b;S=u+v-2;d=(k*S+m-1)//m
    T=S+d-2*a; h=[T//l+int(i<T%l) for i in range(l)]
    r=[v-1-x for x in h];D=[(m-1)*x-(l-1) for x in h]+[m-k]*a
    assert min(h)>=2 and max(h)<=5 and min(r)>=max(h) and min(D)>=0
    assert sum(D)-sum(r)==m*d-k*S>=0
    G=nx.DiGraph();G.add_node('s');G.add_node('t')
    for i in range(l):
        G.add_edge('s',('a',i),capacity=r[i])
        for j in range(u):
            if i!=j:G.add_edge(('a',i),('b',j),capacity=h[j]-1 if j<l else 1)
    for j in range(u):G.add_edge(('b',j),'t',capacity=D[j])
    value,F=nx.maximum_flow(G,'s','t');assert value==sum(r),(m,k,a,b,h,value,sum(r))
    return h,r,D,[[F[('a',i)].get(('b',j),0) for j in range(u)] for i in range(l)]

def jet(m,k,a,b,p,rng,literal=False):
    l=m+k;u,v=l+a,l+b;S=u+v-2;d=(k*S+m-1)//m;h,r,D,f=flow(m,k,a,b)
    gamma=np.vstack([np.eye(m,dtype=np.int64),rng.integers(0,p,(k,m))]);W=[];H=[];idx=[]
    for i in range(u):
        cols=[j for j in range(v) if j!=i] if i<l else list(range(l))
        count=r[i] if i<l else l-2
        Y=rng.integers(0,p,(count,len(cols)));W.append(Y);H.append(null(Y,p));idx.append(cols)
        if H[-1].shape[1]!=(h[i] if i<l else 2):return False
    loss=0
    for j in range(u):
        B=null(gamma[j:j+1],p) if j<l else np.eye(m,dtype=np.int64)
        g=gamma@B%p;rows=[]
        for i in range(l):
            if i!=j:rows.append(np.kron(g[i],H[j][idx[j].index(i)]))
        for i in range(l):
            if i==j:continue
            for s in range(sum(f[i][:j]),sum(f[i][:j+1])):
                y=np.zeros(v,dtype=np.int64);y[idx[i]]=W[i][s]
                vv=y[idx[j]]@H[j]%p;rows.append(np.kron(g[i],vv))
        A=np.array(rows);width=(m-1)*h[j] if j<l else 2*m
        assert A.shape[1]==width and A.shape[0]<=width
        if rank(A,p)!=A.shape[0]:return False
        loss+=width-A.shape[0]
    assert loss==m*d-k*S
    if not literal:return True
    X=[];Y=[];eu=np.eye(u,dtype=np.int64);ev=np.eye(v,dtype=np.int64)
    for i in range(l):X.append(eu[i]);Y.append(ev[i])
    for i in range(u):
        targets=[j for j in range(u) for _ in range(f[i][j])] if i<l else []
        for s,w in enumerate(W[i]):
            x=eu[i].copy()
            if s<len(targets):x[targets[s]]=7
            y=np.zeros(v,np.int64);y[idx[i]]=w;X.append(x);Y.append(y)
    for i in range(l,u):
        for j in range(l,v):X.append(eu[i]);Y.append(ev[j])
    X,Y=np.array(X),np.array(Y);assert len(X)==u*v-S-d
    z=compressed(X,Y,gamma[m:].T,p)
    if z is None or z[1]!=loss:return False
    X[l:]=(X[l:]+11*rng.integers(0,p,X[l:].shape))%p
    Y[l:]=(Y[l:]+11*rng.integers(0,p,Y[l:].shape))%p
    z=compressed(X,Y,gamma[m:].T,p)
    return z is not None and z[2] and z[0]==k*S and z[1]==loss

if __name__=='__main__':
    for p in (1009,1013):
        rng=np.random.default_rng(20261206+p);C=Counter()
        for l in range(3,11):
            for k in range(1,(l-1)//2+1):
                m=l-k
                for a in range((m-1)//2+1):
                    for b in range(a,m-a):
                        S=2*l+a+b-2;d=(k*S+m-1)//m
                        if m*d==k*S:continue
                        for attempt in range(1,9):
                            if random_certificate(m,k,l+a,l+b,d,p,rng):break
                        else:raise RuntimeError(('small supercritical base failed',p,m,k,a,b,d))
                        C['small_bases']+=1;C['small_attempts']+=attempt
        print('GF',p,dict(C),flush=True)
        cases=[(10,1,1,1),(10,1,4,5),(9,2,3,5),(8,3,2,5),(7,4,3,3),(6,5,2,3),(12,11,4,7),(20,3,8,11),(30,1,14,15),(25,24,12,12)]
        for case in cases:
            for attempt in range(1,9):
                if jet(*case,p,rng):break
            else:raise RuntimeError(('jet failed',p,case))
            C['jet_cases']+=1;C['jet_attempts']+=attempt
        for case in cases[:5]:
            for attempt in range(1,9):
                if jet(*case,p,rng,literal=True):break
            else:raise RuntimeError(('finite perturbation failed',p,case))
            C['finite_actual']+=1;C['finite_attempts']+=attempt
        for m,k,u,v,d in [(3,2,7,9,12),(5,2,9,14,10),(4,3,10,11,19),(6,2,9,16,10),(8,3,12,18,13)]:
            assert m*d>k*(u+v-2)
            for attempt in range(1,9):
                if random_certificate(m,k,u,v,d,p,rng):break
            else:raise RuntimeError(('above ceil failed',p,m,k,u,v,d))
            C['above_ceil']+=1;C['above_ceil_attempts']+=attempt
        print('GF',p,'final',dict(C),flush=True)
    count=0
    for l in range(11,31):
        for k in range(1,(l-1)//2+1):
            m=l-k
            for a,b in sorted({(0,0),(0,m-1),(1,m-2),((m-1)//2,m-1-(m-1)//2),(1,1)}):
                if a<=b and a+b<m:flow(m,k,a,b);count+=1
    print('bounded reverse flow checks',count,'PASS',flush=True)

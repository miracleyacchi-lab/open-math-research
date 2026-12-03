"""Exact modular verification. No network."""
import argparse
import numpy as np
from base import rank,null,scalar,literal

def groups(sizes):
    off=np.cumsum([0]+sizes)
    return [list(range(off[i],off[i+1])) for i in range(len(sizes))]
def qdim(a,b,r,n):return max(0,(a-n)*(b-n)-(r-n))
def ev(x,y):return np.outer(x,y).ravel()
def kernels(X,Y,G,p):
    r,a=X.shape;b=Y.shape[1]
    if rank(scalar(X,Y),p)!=r:return None
    out=[]
    for I in G:
        P,Q=null(X[I],p),null(Y[I],p)
        if P.shape[1]!=a-len(I) or Q.shape[1]!=b-len(I):return None
        Xq,Yq=X@P%p,Y@Q%p;H=null(scalar(Xq,Yq),p)
        if H.shape[1]!=qdim(a,b,r,len(I)):return None
        out.append((Xq,Yq,H))
    return out

def projected(G,O,M,K,p,tau=None):
    off=np.cumsum([0]+[H.shape[1] for X,Y,H in K]);rows=[]
    dest={k:(v,) for k,v in O.items()};dest.update(M)
    for (g,j),H in dest.items():
        for k in range(j+1,len(G[g])):
            w={h:1 for h in H}
            if tau is not None:
                for h in dest.get((g,k),()):w[h]=(w.get(h,0)-pow(tau,k-j,p))%p
            for i,l in ((G[g][j],G[g][k]),(G[g][k],G[g][j])):
                row=np.zeros(off[-1],np.int64)
                for h,v in w.items():
                    X,Y,N=K[h];row[off[h]:off[h+1]]=v*(ev(X[i],Y[l])@N%p)%p
                rows.append(row)
    return np.array(rows,np.int64),off[-1]

def limit_component(a,b,n,edges,d,ordinary,p,seed):
    V=len(ordinary);r=(a-n)*(b-n)+n-d
    G=groups([n]*V+[2]*len(edges)+[2]*sum(ordinary));assert sum(map(len,G))<=r
    near={};M={};O={};cur=V+len(edges)
    for e,(h,t) in enumerate(edges):
        i,j=G[V+e];near[i]=G[h][0];near[j]=G[t][0];M[V+e,0]=(h,t)
    for h,k in enumerate(ordinary):
        for _ in range(k):O[cur,0]=h;cur+=1
    N=V*n+2*len(edges);assert N<=b
    deg=[sum(h in e for e in edges) for h in range(V)]
    assert all(2*ordinary[h]+deg[h]<=d for h in range(V))
    assert all(not k or (a-n)//2*((b-N)//2)>=k for k in ordinary)
    rng=np.random.default_rng(seed)
    for attempt in range(1,12):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        U=rng.integers(0,p,(r,a),dtype=np.int64);X0=X.copy()
        for i,j in near.items():X0[i]=X[j]
        K=[]
        for h in range(V):
            P,Q=null(X[G[h]],p),null(Y[G[h]],p)
            if P.shape[1]!=a-n or Q.shape[1]!=b-n:break
            Xq,Yq=X0@P%p,Y@Q%p;Xm=Xq.copy()
            for i,j in near.items():
                if j in G[h]:Xm[i]=U[i]@P%p
            W=null(scalar(Xm,Yq),p)
            if W.shape[1]!=d:break
            K.append((Xq,Yq,W))
        if len(K)!=V:continue
        S,cols=projected(G,O,M,K,p)
        z=2*sum(ordinary)
        for h,t in edges:
            assert not np.any(S[z,h*d:(h+1)*d]);assert not np.any(S[z+1,t*d:(t+1)*d]);z+=2
        if rank(S,p)!=len(S):continue
        good=[]
        for eps in (1,2,3):
            Xe=X0.copy()
            for i in near:Xe[i]=(X0[i]+eps*U[i])%p
            Hs=[]
            for h in range(V):
                P,Q=null(Xe[G[h]],p),null(Y[G[h]],p);Xq,Yq=Xe@P%p,Y@Q%p
                W=null(scalar(Xq,Yq),p)
                if W.shape[1]!=d:break
                Hs.append((Xq,Yq,W))
            if len(Hs)==V:
                A,_=projected(G,O,M,Hs,p)
                if rank(A,p)==len(A):good.append(eps)
        if good:break
    else:raise AssertionError(('component failure',a,b,edges,d,ordinary,p))
    print('COMPONENT',dict(a=a,b=b,r=r,edges=edges,degree=deg,ordinary=ordinary,deficit=cols,rank=len(S),prime=p,epsilon=good,attempt=attempt),flush=True)

def plan(a,b):
    s=a+b-2;r=(a-3)*(b-3)-2
    assert a>=8 and b>=max(21,a+4) and s%4==1 and r%(3*s-1)==0
    l=r//(3*s-1);c=l*s;u=(s-1)//4
    assert l>=2 and b<=c<=(a-1)*(b-1) and l*u>=3
    G=groups([2]*l+[3]*((s-1)*l));assert len(G)==c and sum(map(len,G))==r
    stars=[list(range(l+4*i,l+4*i+4)) for i in range(l*u)];O={};M={}
    for j,H in enumerate(stars):
        h,*leaves=H;donor=stars[(j+1)%len(stars)];ordinary=stars[(j+2)%len(stars)]
        for i,t in enumerate(leaves):M[donor[i],1]=(h,t);O[ordinary[i],0]=t
        O[donor[3],1]=h
    for i in range(l):O[i,0]=(i+1)%l
    for i,H in enumerate(stars):O[H[3],0]=i//u
    assert set(O).isdisjoint(M) and set(O)|set(M)=={(g,j) for g,I in enumerate(G) for j in range(len(I)-1)}
    budget=[0]*c
    for (g,j),h in O.items():assert g!=h;budget[h]+=2*(len(G[g])-1-j)
    for (g,j),(h,t) in M.items():assert g not in (h,t) and h!=t and j==len(G[g])-2;budget[h]+=1;budget[t]+=1
    assert budget==[qdim(a,b,r,len(I)) for I in G] and r*(a+b+c-2)==a*b*c
    for j,H in enumerate(stars):
        protected=set(H+stars[(j+1)%len(stars)][:3])
        assert all(g not in protected for (g,k),h in O.items() if h in H)
        assert b-18>=3 and a-3>=3
    lengths=[0,0]
    for w in [3]*u+[2]:lengths[lengths.index(min(lengths))]+=w
    assert max(lengths)<=b-2 and a-2>=6
    return G,O,M,r,c

def global_case(a,b,p,seed):
    G,O,M,r,c=plan(a,b);rng=np.random.default_rng(seed)
    for attempt in range(1,10):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        K=kernels(X,Y,G,p)
        if K is None:continue
        S,d=projected(G,O,M,K,p);assert S.shape==(d,d)
        if rank(S,p)!=d:continue
        for tau in (1,2,3,4,5):
            A,_=projected(G,O,M,K,p,tau)
            if rank(A,p)==d:break
        else:continue
        break
    else:raise AssertionError(('global',a,b,p))
    Z0=np.zeros((r,c),np.int64);Z1=Z0.copy()
    for g,I in enumerate(G):Z0[I,g]=1
    for (g,j),h in O.items():Z1[G[g][j],h]=pow(tau,j,p)
    for (g,j),H in M.items():Z1[G[g][j],list(H)]=pow(tau,j,p)
    fn=f'witness_{a}_{b}_{c}_{p}.npz';np.savez_compressed(fn,X=X,Y=Y,Z0=Z0,Z1=Z1,p=p)
    print('GLOBAL',dict(shape=(a,b,c),r=r,prime=p,corank0=d,rank_limit=rank(S,p),rank_actual=rank(A,p),tau=tau,stars=len(M)//3,attempt=attempt,certificate=fn),flush=True)

def arithmetic():
    cases=[]
    for a in range(8,65):
        for b in range(max(a+4,21),500):
            s=a+b-2;r=(a-3)*(b-3)-2
            if s%4!=1 or r%(3*s-1):continue
            l=r//(3*s-1);c=l*s
            if l>=2 and b<=c<=(a-1)*(b-1) and l*(s-1)//4>=3:
                plan(a,b);cases.append((a,b,c,r))
    for j in range(10000):
        for l in (4*j+5,4*j+2):
            a=3*l+4;b=(l+1)*(9*l+5);s=a+b-2;r=(a-3)*(b-3)-2;c=l*s;u=(s-1)//4
            assert r==(3*s-1)*l and s%4==1 and b>=max(21,a+4) and l>=2 and b<=c<=(a-1)*(b-1) and l*u>=3
            assert 2*(b-2)>=3*u+5
    print('ARITHMETIC',len(cases),'explicit_family',20000,'first',sorted(cases,key=lambda x:x[0]*x[1]*x[2])[:5],flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['local','global','arithmetic']);args=ap.parse_args()
    if args.mode=='arithmetic':arithmetic()
    if args.mode=='local':
        for p in (1009,1013):
            cases=[(6,16,2,[(0,1),(0,2),(0,3)],3,[0,1,1,1]),(5,12,2,[(0,1),(1,2),(2,0)],2,[0,0,0]),(5,8,2,[(0,1),(0,1)],2,[0,0]),(6,16,2,[(0,1),(1,2)],4,[1,1,1]),(7,21,2,[(0,1),(1,2),(2,3),(3,0),(0,2)],4,[0,1,0,1]),(6,21,2,[(0,1),(0,2),(0,3),(0,4)],4,[0,1,1,1,1])]
            for j,z in enumerate(cases):limit_component(*z,p,20261203+p*101+j)
        print('LOCAL_DONE',2*len(cases),flush=True)
    if args.mode=='global':
        for p in (1009,1013):global_case(14,21,p,20261203+p*101)
        print('GLOBAL_DONE',2,flush=True)

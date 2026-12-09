"""Certify the one failed sufficient-condition block, NOT the full square matrix.
Literal residual after first m independent full marks, then rowwise elimination
of the remaining own marks. All other blocks pass the grouped proof inequalities.
"""
import sys,time
import numpy as np
from path import plan
from verify import R,table
from rank_exact import vectors,echelon,kernel,simple_rank

def groups_for(S,B,G):
    if not S: assert (B,G)==(0,1);return []
    n=S//2;t=table(G,1<<n.bit_length());assert t[n]==(B,G)
    g=[]
    while n:
        h=next(h for h in range(2,G+1) if h*(h-1)//2<=n and (t[n-h*(h-1)//2][0]+h,max(h,t[n-h*(h-1)//2][1]))==t[n]);g.append(h);n-=h*(h-1)//2
    assert sum(g)==B and sum(h*(h-1) for h in g)==S and max(g)==G
    return g

def certify(a,m,p):
    cost,path=plan(a,m);r=R(a,m)
    assert cost==10 and path[0][-1] and all(not x[-1] for x in path[1:])
    for d,k,prev,S,B,G,why in path:groups_for(S,B,G)
    d,k,prev,S,B,G,why=path[0];sizes=groups_for(S,B,G);assert d==3 and k>=m
    # All labels r exist, first k own, k..k+B-1 outgoing; distinct actual long factors.
    tag=f'structured-minrank-triple/{a}/{m}'
    X=vectors(tag+'/own',k,3)%p;Y=vectors(tag+'/y',r,m)%p;Z=vectors(tag+'/z',r,m)%p
    Y[:m]=np.eye(m,dtype=np.int64);Z[:m]=np.eye(m,dtype=np.int64)
    t=np.arange(1,m+1,dtype=np.int64);assert m<p
    X[:m]=np.array([np.ones(m,dtype=np.int64),t,t*t]).T%p
    # Annihilator of first m full marks: diagonal zero; each offdiagonal is scalar times cross vector.
    V=np.empty((m,m,3),dtype=np.int64);V[:,:,0]=t[:,None]*t[None,:];V[:,:,1]=-t[:,None]-t[None,:];V[:,:,2]=1;V%=p
    assert all(not np.any((V[i]@X[i])%p) for i in range(m))
    # Cross rows: actual outgoing groups and one actual sender direction per group.
    Iy=[];Iz=[];Q=[];offset=k
    dirs=vectors(tag+'/sender',len(sizes),3)%p
    for g,w in zip(sizes,dirs):
        assert np.any(w)
        for j in range(offset,offset+g):
            for l in range(offset,offset+g):
                if j!=l:Iy.append(j);Iz.append(l);Q.append(w)
        offset+=g
    assert offset==k+B and len(Q)==S
    Iy=np.array(Iy,dtype=int);Iz=np.array(Iz,dtype=int);Q=np.asarray(Q,dtype=np.int64).reshape(-1,3)
    # Eliminate first long arm of k-m further own marks independently for each row.
    Ns=[];inds=[];dots=[]
    for i in range(m):
        J=np.array([j for j in range(m) if i!=j]);D=(X[m:k]@V[i,J].T)%p
        H,rk=kernel(D*Z[m:k,J]%p,p)
        assert rk==k-m
        Ns.append(H);inds.append(J);dots.append(D)
    W=sum(H.shape[1] for H in Ns);Mrows=3*(r-m)+(k-m)*m+S
    assert Mrows>=W
    M=np.zeros((Mrows,W),dtype=np.int64);pos=0
    for i,(J,H,D) in enumerate(zip(inds,Ns,dots)):
        A=np.zeros((Mrows,m-1),dtype=np.int64)
        yz=(Y[m:,i,None]*Z[m:,J])%p
        A[:3*(r-m)]=(yz[:,None,:]*V[i,J].T[None,:,:]).reshape(-1,m-1)%p
        # second long arm, one row per additional mark and output column j.
        for l in range(k-m):
            A[3*(r-m)+l*m+J,np.arange(m-1)]=(Y[m+l,i]*D[l])%p
        if S:
            A[-S:]=(Y[Iy,i,None]*Z[Iz[:,None],J[None,:]]%p)*((Q@V[i,J].T)%p)%p
        assert (m-1)*p*p<2**53
        M[:,pos:pos+H.shape[1]]=(A.astype(np.float64)@H.astype(np.float64)).astype(np.int64)%p
        pos+=H.shape[1]
    assert pos==W
    print('TRIPLE_START',a,m,p,'r',r,'own',k,'S',S,'groups',sizes,'matrix',M.shape,flush=True)
    rank=len(echelon(M,p,block=64)[1]);print('TRIPLE_RESULT',a,m,p,rank,W,'PASS' if rank==W else 'FAIL',flush=True)
    return rank==W
if __name__=='__main__':
    for a,m in [(int(q.split(',')[0]),int(q.split(',')[1])) for q in sys.argv[1:]]:
        certify(a,m,1009)

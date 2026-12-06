"""Explicit elimination of active collision constraints and inactive complement."""
from verify import rref,rank,null,bound
import numpy as np
from random import Random

def build(a,b,c,ms,ts,p,attempt=0):
    r=sum(ms); rng=Random(8612217+a*1009+b*37+c*3+p+7919*attempt)
    def rnd(n,k):return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a); Z=rnd(r,c); I=[]; off=0
    for i,m in enumerate(ms):I.append(list(range(off,off+m)));off+=m
    g=[j for j,m in enumerate(ms) for _ in range(m)]
    V=np.zeros((r,b),dtype=np.int64)
    for i in range(b):
        if I[i] and ts[i]:V[np.ix_(I[i],ts[i])]=rnd(ms[i],len(ts[i]))
    XX=[];ZZ=[];active=[];inactive=[];q=[];s=[];index=[]
    for j in range(b):
        NX=null(X[I[j]],p);NZ=null(Z[I[j]],p)
        q.append(NX.shape[1]);s.append(NZ.shape[1]);assert q[j]==a-ms[j] and s[j]==c-ms[j]
        XX.append(X@NX%p); zz=Z@NZ%p
        act=[i for i in range(r) if j in ts[g[i]]];active.append(act)
        inactive.append([i for i in range(r) if g[i]!=j and i not in act]);index.append({i:k for k,i in enumerate(act)})
        # Right-coordinate basis with independent active z's first.
        R=zz[act];_,pv=rref(R,p);assert len(pv)==len(act)
        B=np.vstack((R,np.eye(s[j],dtype=np.int64)[[k for k in range(s[j]) if k not in pv]]))
        Inv,_=rref(np.hstack((B,np.eye(s[j],dtype=np.int64))),p);BI=Inv[:,s[j]:]
        assert np.array_equal(B@BI%p,np.eye(s[j],dtype=np.int64))
        ZZ.append(zz@BI%p)
    W=[];width=[]; pos=[]
    for g0 in range(b):
        offsets=np.cumsum([0]+[q[j] for j in ts[g0]])
        ws=[]; pos.append({j:(offsets[l],offsets[l+1]) for l,j in enumerate(ts[g0])})
        for i in I[g0]:
            mat=[]
            for l,j in enumerate(ts[g0]):
                row=np.zeros(offsets[-1],dtype=np.int64);row[offsets[l]:offsets[l+1]]=XX[j][i];mat.append(row)
            for i2 in I[g0]:
                if i2==i:continue
                row=np.concatenate([(int(V[i2,j]-V[i,j])*XX[j][i2])%p for j in ts[g0]]) if ts[g0] else np.zeros(0,dtype=np.int64)
                mat.append(row)
            N=null(np.array(mat,dtype=np.int64).reshape(len(mat),int(offsets[-1])),p)
            expected=max(0,sum(q[j]-1 for j in ts[g0])-(ms[g0]-1));assert N.shape[1]==expected,(g0,i,N.shape,expected)
            ws.append(N)
        W.append(ws);width.append(sum(z.shape[1] for z in ws))
    blocks={};height=[];compdef=0
    for j in range(b):
        act=active[j];ina=inactive[j];co=s[j]-len(act)
        H=np.array([np.outer(XX[j][l],ZZ[j][l,len(act):]).ravel() for l in ina],dtype=np.int64).reshape(len(ina),q[j]*co)
        L=null(H.T,p).T
        assert rank(H,p)==min(H.shape),(j,H.shape)
        height.append(L.shape[0]);compdef+=max(0,H.shape[1]-H.shape[0])
        for g0 in range(b):
            if j not in ts[g0]:continue
            lo,hi=pos[g0][j]; cols=[]
            for i,N in zip(I[g0],W[g0]):
                Zcoef=ZZ[j][ina,index[j][i]]
                local=(XX[j][ina]@N[lo:hi])%p
                cols.append((Zcoef[:,None]*local)%p)
            blocks[j,g0]=(L@np.hstack(cols))%p
    return blocks,height,width,compdef


def check(a,b,c,m,t,p):
    ms=[m]*b;ts=[[(g+i)%b for i in range(1,t+1)] for g in range(b)]
    B,H,W,C=build(a,b,c,ms,ts,p)
    assert C==0
    diag=[rank(B[j,(j-1)%b],p) for j in range(b)]
    assert all(v==min(H[j],W[(j-1)%b]) for j,v in enumerate(diag)),(diag,W)
    # Scale each group/target incidence independently: matching entries weight 1,
    # off-matching entries epsilon. The zero limit is a direct block diagonal.
    A=[]
    for eps in (0,1,2):
        J=np.vstack([np.hstack([(B[j,g]*(1 if g==(j-1)%b else eps))%p if (j,g) in B else np.zeros((H[j],W[g]),dtype=np.int64) for g in range(b)]) for j in range(b)])
        A.append(rank(J,p))
    assert A[0]==min(sum(H),sum(W)) and max(A[1:])==A[0]
    print(f'{a}x{b}x{c} r={b*m} p={p} shared residual {sum(H)}x{sum(W)} matched={diag} ranks eps=0,1,2: {A}',flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for a,b,c,m,t in [(7,7,16,4,2),(9,9,32,6,3),(9,10,34,6,3),(10,10,27,6,2),(12,12,44,8,3),(9,9,31,6,3),(9,9,33,6,3),(12,12,45,8,3)]:
            check(a,b,c,m,t,p)

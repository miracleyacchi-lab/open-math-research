"""Exact GF(1009) normalized genuinely shared block audit. No full original tangent run."""
from pathlib import Path
import sys
sys.path[:0]=[str(Path(__file__).resolve().parent/'../h3_g39')]
from local import kernel
from literal import rank_reduce,P
import numpy as np
from gates import data

def rank(x):return rank_reduce(x)[0]
def choose(cols,forced,k):
    selected=[];rs=[]
    if forced is not None:
        j,v=forced;assert np.any(v%P);selected.append(j);rs.append(v)
    for j,v in cols:
        if j in selected:continue
        if rank(np.array(rs+[v]))>len(rs):
            selected.append(j);rs.append(v)
            if len(rs)==k:break
    assert len(rs)==k
    return selected

def check(n,k,t):
    a,b,c,R,E,Y,d,delta,mm,mx,kk,kx,fixed,gates=data(n,k,t);assert all(gates)
    C=c//(k+1)
    # exact global source sizes of the cyclic repeated-low schedule, first block J=0,...,n-1
    M=[C+(k-1)*((n*C+a-1-h)//a) for h in range(a)]
    K=[b-x for x in M];assert sum(M)==R and sum(K)==E
    J=list(range(n));H=list(range(n,a));g0=n
    tt=np.arange(1,k+1,dtype=np.int64)
    W=[np.zeros(k,dtype=np.int64)]+[np.array([pow(int(t0),d*j,P) for t0 in tt],dtype=np.int64) for j in range(n)]
    # high exports: each pair (h,g) gets a dedicated chain.
    forced=[(h,g) for g in H for h in H if h!=g]+[None]*(delta-n*(n+1))
    p=[np.ones(k,dtype=np.int64)]
    for i in range(d-1):
        p.append(p[-1]*(100+i-tt)%P*np.array([pow(int((200+i-t0)%P),-1,P) for t0 in tt])%P)
    # per source velocity assignments, first k low and first high centres fixed
    V=[np.zeros((M[h],a),dtype=np.int64) for h in range(a)]
    for h in J:V[h][:k,g0]=tt
    used=[k]*n+[1]*(n+1);exports=[];turn=0;relay_count={g:0 for g in H[1:]}
    def low_fixed(s,g=None):
        nonlocal turn
        h=J[turn%n];turn+=1;j=used[h];used[h]+=1;assert j<M[h]
        V[h][j,g0]=s
        if g is not None:V[h][j,g]=1
    for z,fo in enumerate(forced):
        # Each relay uses two edges; group by central vertex so repeated P0 labels use distinct sources.
        edges=[[] for _ in range(d)]
        for j in range(d-1):
            g=H[1+(sum(relay_count.values())%n)];relay_count[g]+=1
            edges[j].append((100+j,g))
            edges[j+1].append((200+j,g))
        if fo is not None and fo[1]!=g0:edges[0].append((500,fo[1]))
        for es in edges:
            assert len(es)<=n
            for s,g in es:low_fixed(s,g)
        cols=[((j,h,g0),p[j]*(W[h-n]-W[0])%P) for j in range(d) for h in H[1:]]
        f=None
        if fo is not None:
            h,g=fo
            if g==g0:f=((0,h,g),W[h-n]-W[0])
            else:f=((-1,h,g),-(500-tt)*(W[h-n]-W[g-n])%P)
        selected=choose(cols,f,k)
        for j,h,g in selected:
            # ordinary at that chain's assigned vertex, otherwise a distinct true derivative
            if fo==(h,g) and (g!=g0 or j==0):
                i=0
            else:
                assert g==g0 and h!=g0
                i=used[h];used[h]+=1;assert i<M[h];V[h][i,g0]=1
            exports.append((h,i,g,W[h-n]-W[g-n]))
    # all fixed hub baseline rows
    for _ in range(K[g0]-n*k-d*delta):low_fixed(17)
    # remaining external low labels; their primary receiver is noncentral.
    slots=[(h,j) for h in J for j in range(used[h],M[h])]
    others=[g for g in H[1:] for _ in range(K[g]-2*n-relay_count[g])]
    assert len(slots)==len(others)
    for (h,j),g in zip(slots,others):V[h][j,g]=1
    # high residual derivative allocations to J
    rest=[(h,j) for h in H for j in range(used[h],M[h])]
    goals=[g for g in J for _ in range(K[g]-(n+1)-k*(n-1))]
    assert len(rest)==len(goals)
    high_local=[]
    for (h,j),g in zip(rest,goals):V[h][j,g]=1;high_local.append((h,j,g))
    rng=np.random.default_rng(560000+n*1000+k*10+t)
    YY=[rng.integers(P,size=(b,m),dtype=np.int64) for m in M]
    PP=[kernel(y.T).T for y in YY]
    assert all(p0.shape==(K[g],b) for g,p0 in enumerate(PP))
    py=[[p0@y%P for y in YY] for p0 in PP]
    # high lane true normalized projected rows; low exports are original cross rows divided by eps.
    for g in J:
        rows=[py[g][h][:,0] for h in H]
        rows.extend(py[g][h][:,j] for h,j,gg in high_local if gg==g)
        rows.extend(py[g][h][:,l] for h in J if h!=g for l in range(k))
        assert len(rows)==K[g] and rank(rows)==K[g]
    # low lanes: eliminate the active B-arms and take the actual quotient of all retained rows.
    starts=np.cumsum([0]+[K[g] for g in H]);dim=starts[-1]
    allQ=[]
    for l in range(k):
        rows=[]
        for h in J:
            rows.append(np.concatenate([py[g][h][:,l] for g in H]))
            # Ordinary A-arms are separate g rows, not their sum (replace above).
            rows.pop()
            for ii,g in enumerate(H):
                x=np.zeros(dim,dtype=np.int64);x[starts[ii]:starts[ii+1]]=py[g][h][:,l];rows.append(x)
            for j in range(M[h]):
                if j!=l:
                    rows.append(np.concatenate([(V[h][j,g]-V[h][l,g])*py[g][h][:,j]%P for g in H]))
        assert len(rows)==dim-delta,(len(rows),dim,delta)
        Q=kernel(np.array(rows,dtype=np.int64));assert Q.shape==(dim,delta)
        allQ.append(Q)
    # projected genuine exports (correct common y and genuine third-factor differences).
    X=[]
    for h,j,g,w in exports:
        ii=g-n;v=py[g][h][:,j]
        X.append(np.concatenate([int(w[l])* (v@allQ[l][starts[ii]:starts[ii+1]]%P)%P for l in range(k)]))
    assert len(X)==k*delta and rank(X)==k*delta
    print('PASS shape',a,b,c,'n,k,d',n,k,d,'M,K',M,K,'local delta',delta,'high+low normalized total',(k+1)*E,'export quotient rank',k*delta,flush=True)

if __name__=='__main__':
    for args in [(2,4,27),(3,5,13),(3,4,30),(3,7,27)]+([(3,10,28)] if "--extended" in sys.argv else []):
        check(*args)

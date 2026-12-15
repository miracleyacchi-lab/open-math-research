from check import *
from family import star,fmt
from random import Random

def rmax(B):
    r=(B+1)//2
    if (r-B)%2:r-=1
    return r

def pairgate(A,B,C):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not(A%2==0 and A>=6 and B>=5 and L<C<(A-1)*(B-1) and C>=2*B and m==B and 0<q<s):return
    M=B+1;k=B-1;j=s-q
    if k*(C-M)>2*(R-M):return
    D=max(0,B*(C-B)-2*(R-B));H,e=divmod(D,M);r=rmax(B);x=(B*B-r)//2-(2*B+1)
    if not(1<=e<=r and j>=2 and j*H+(j+1)//2<=q and R-2*B-(2*H+1)*M>=x):return
    return R,j,H,e,r,x,q

def local_coordinate(B,r,seed):
    rng=np.random.default_rng(seed);M=B+1;n=(B*B-r)//2;x=n-2*B-1
    assert 1<=r<=M//2 and (B-r)%2==0 and x>=0
    # odd cycles on all B coordinates
    cyc=[list(range(B))] if B%2 else [[0,1,2],list(range(3,B))]
    nxt={};edges=[]
    for a,cc in enumerate(cyc):
        assert len(cc)%2
        for j,k in enumerate(cc):
            nxt[k]=cc[(j+1)%len(cc)]
            count=(B-r)//2 if a==0 and j%2==0 else (B+r)//2 if a==0 else B//2
            edges.extend([k]*count)
    assert len(edges)==n
    mark=edges.pop(edges.index(0))
    selected=[]
    for _ in range(r):
        i=next(i for i,k in enumerate(edges) if k!=0 and nxt[k]!=0);selected.append(edges.pop(i))
    labels=selected+[mark]+edges
    assert len(labels)==n and r<M
    # source labels are first M, marker index r. other low labels etc are later.
    Z=np.ones((n,B),dtype=np.int64)
    a=np.arange(1,n+1)
    if n>=P:return # finite test only; proof Vandermonde over C
    for j in range(1,B):Z[:,j]=Z[:,j-1]*a%P
    E=np.eye(B,dtype=np.int64);T=np.zeros((B,B),dtype=np.int64)
    for k,v in nxt.items():T[v,k]=1
    counts=[set() for _ in range(B)]
    for i,k in enumerate(labels):
        counts[k].add(i);counts[nxt[k]].add(i)
        if i<r:counts[0].add(i)
    assert all(len(c)==B and rank(Z[sorted(c)])==B for c in counts)
    return n,x

def generic_block(B,r,seed):
    rng=np.random.default_rng(seed);M=B+1;n=(B*B-r)//2;x=n-2*B-1
    own=rng.integers(P,size=(B,B),dtype=np.int64);Q=quotient_from(own,np.arange(1,B+1))
    Y=rng.integers(P,size=(B,M),dtype=np.int64);W=kernel(Y)
    if W.shape!=(M,1) or W[r,0]==0:return
    oth=rng.integers(P,size=(B,B+x),dtype=np.int64)
    Z=rng.integers(P,size=(M,B),dtype=np.int64);U=rng.integers(P,size=(x,B),dtype=np.int64)
    t=np.arange(1,M+1);V=np.zeros((M,2),dtype=np.int64);V[r,0]=1
    rows=[];ds=[]
    for i in range(M):
        vv=partial(Y,t,W,np.eye(1,dtype=np.int64),Q,V,i)
        rows.extend(np.outer(v,Z[i]).ravel()%P for v in vv[:2])
        if i<r:
            w=W[r,0]*pow(int(t[r]-t[i])%P,-1,P)%P
            assert np.array_equal(vv[2],w*(Q[0]@Y[:,r])%P)
            ds.append(np.outer(vv[2],Z[i]).ravel()%P)
    for i in range(B+x):
        z=np.eye(B,dtype=np.int64)[i] if i<B else U[i-B]
        rows.extend(np.outer(pp@oth[:,i]%P,z).ravel()%P for pp in Q)
    if rank(rows)!=2*n or rank(rows+ds)!=B*B:return
    return 2*n,r

def pair_verify(A,B,C,seed,emit):
    R,j,H,e,r,x,q=pairgate(A,B,C);s=A//2;M=[B]*j+[B+1]*q
    # construct disjoint primary donors and shared donor per pair
    rng=np.random.default_rng(seed);Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y]
    p=[[] for _ in M];at=j
    for g in range(j):
        for h in range(at,at+H):p[h]=[g]
        at+=H
    for g in range(0,j,2):
        p[at]=[g,g+1] if g+1<j else [g];at+=1
    assert at<=s
    V=[{g:rng.integers(P,size=(M[h],2),dtype=np.int64) for g in pp} for h,pp in enumerate(p)]
    # construct unrestricted raw third factors for literal check. For a shared source use support markers
    for h,pp in enumerate(p):
        if len(pp)==2:
            for a,g in enumerate(pp):
                V[h][g][:]=0
                marker=r if a==0 else 0 # outside the selected left/right subsets
                V[h][g][marker,0]=1
    Z=[rng.integers(P,size=(v,C),dtype=np.int64) for v in M]
    # combined genuine normalized rows for all low targets with shared rows not duplicated.
    # first annihilate each target's own third factors, then put true ordinary rows one-block
    K=[2*B-v for v in M];S=[kernel(z) for z in Z]
    off=np.cumsum([0]+[K[g]*S[g].shape[1] for g in range(j)]);rows=[]
    for g in range(j):
        for h in range(s):
            if h==g:continue
            for i in range(M[h]):
                for pp in Q[g]:
                    row=np.zeros(off[-1],dtype=np.int64);row[off[g]:off[g+1]]=np.outer(pp@Y[h][:,i]%P,Z[h][i]@S[g]%P).ravel()%P;rows.append(row)
    for h,pp in enumerate(p):
        if not pp:continue
        for i in range(M[h]):
            row=np.zeros(off[-1],dtype=np.int64)
            for g in pp:
                vv=partial(Y[h],t[h],W[h],np.eye(1,dtype=np.int64),Q[g],V[h][g],i)[2]
                row[off[g]:off[g+1]]=np.outer(vv,Z[h][i]@S[g]%P).ravel()%P
            rows.append(row)
    if rank(rows)!=off[-1]:return
    own=[]
    if emit:
        for h in range(s):
            for i in range(M[h]):
                xx=np.zeros(A,dtype=np.int64);xx[2*h:2*h+2]=[1,t[h][i]]
                for g,vv in V[h].items():xx[2*g:2*g+2]=17*vv[i]%P
                own.append([xx.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return int(off[-1]),{'shape':[A,B,C],'owners':own} if emit else None

if __name__=='__main__':
    samples=0;retries=0
    for B in range(5,35):
        for r in range(1,rmax(B)+1):
            if (B-r)%2:continue
            if not local_coordinate(B,r,42):continue
            samples+=1
            if B<=15:
                for a in range(10):
                    v=generic_block(B,r,20261215+a)
                    if v:break
                    retries+=1
                assert v,(B,r)
    print('general cyclic local coordinate certificates',samples,'GF generic retries',retries,flush=True)
    good=[];co=Counter()
    for A in range(6,120,2):
        for B in range(5,25):
            for C in range(A+B-1,min((A-1)*(B-1),5*A)):
                v=pairgate(A,B,C)
                if not v:continue
                co['pair']+=1
                if star(A,B,C):continue
                co['outside_unsplit_star']+=1;good.append((A*B*C,A,B,C,v))
    print('pair arithmetic',dict(co),'first',sorted(good)[:20],flush=True)
    cand=sorted(good);seen=set();witness=[]
    for _,A,B,C,v0 in cand:
        if B in seen or A*B*C>25000:continue
        seen.add(B)
        for a in range(12):
            v=pair_verify(A,B,C,20261215+a,True)
            if v:break
        assert v,(A,B,C,v0)
        print('true coupled normalized low rank',A,B,C,v0,v[0],'retry',a,flush=True)
        witness.append(v[1])
        if len(witness)>=4:break
    Path(__file__).with_name('literal_pair.json').write_text(json.dumps(witness,separators=(',',':')))
    for w in witness:verify(w)
    print('PASS',flush=True)

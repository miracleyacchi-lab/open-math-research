from local_split import *
from gates import multi,fmt
from math import ceil

def verify_graph(A,B,C,seed,force_v=None,emit=False):
    R,m,q,K,j,H,e,G,v,d,r,x=multi(A,B,C,force_v)
    s=A//2;M=[m]*j+[m+1]*q;D=[u-B for u in M];Ks=[2*B-u for u in M]
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(B,u),dtype=np.int64) for u in M];tt=[np.arange(1,u+1) for u in M]
    Z=[rng.integers(P,size=(u,C),dtype=np.int64) for u in M];Ws=[kernel(y) for y in Y];Q=[quotient_from(y,t) for y,t in zip(Y,tt)];S=[kernel(z) for z in Z]
    Psend=[[] for _ in M];at=j
    for g in range(j):
        for h in range(at,at+H):Psend[h]=[g]
        at+=H
    clusters=[list(range(g,min(g+v,j))) for g in range(0,j,v)]
    for cl in clusters:Psend[at]=cl;at+=1
    assert at<=s
    V=[{g:rng.integers(P,size=(M[h],2),dtype=np.int64) for g in gs} for h,gs in enumerate(Psend)]
    p=len(partition(K,d,r)[0]);shared={}
    for h,gs in enumerate(Psend):
        if len(gs)<2:continue
        w=Ws[h]@rng.integers(P,size=(D[h],1),dtype=np.int64)%P
        if np.any(w==0):return
        shared[h]=w
        for a,g in enumerate(gs):
            I=set(range(a*r,(a+1)*r));mark=[i for i in range(M[h]) if i not in I][:p]
            assert len(mark)==p
            V[h][g][:]=0
            for i in mark:V[h][g][i,0]=pow(int(w[i,0]),-1,P)
    ranks=[]
    for cl in clusters:
        offset=np.cumsum([0]+[Ks[g]*S[g].shape[1] for g in cl]);rows=[]
        for a,g in enumerate(cl):
            for h in range(s):
                if h==g:continue
                for i in range(M[h]):
                    for pp in Q[g]:
                        row=np.zeros(offset[-1],dtype=np.int64)
                        row[offset[a]:offset[a+1]]=np.outer(pp@Y[h][:,i]%P,Z[h][i]@S[g]%P).ravel()%P;rows.append(row)
        for h,gs in enumerate(Psend):
            if not set(gs)&set(cl):continue
            assert set(gs)<=set(cl)
            W=shared.get(h,Ws[h]);I0=np.eye(W.shape[1],dtype=np.int64)
            for i in range(M[h]):
                R0=np.zeros((W.shape[1],offset[-1]),dtype=np.int64)
                for g in gs:
                    a=cl.index(g);vs=partial(Y[h],tt[h],W,I0,Q[g],V[h][g],i)[2:]
                    R0[:,offset[a]:offset[a+1]]=np.stack([np.outer(x,Z[h][i]@S[g]%P).ravel()%P for x in vs])
                rows.extend(R0)
        rk=rank(rows)
        if rk!=offset[-1]:return
        ranks.append(int(rk))
    # check high ordinary rank as well on same unrestricted parameters
    for g in range(j,s):
        rows=[]
        for h in range(s):
            if h==g:continue
            for i in range(M[h]):
                rows.extend(np.outer(p0@Y[h][:,i]%P,Z[h][i]@S[g]%P).ravel()%P for p0 in Q[g])
        if rank(rows)!=Ks[g]*S[g].shape[1]:return
    raw=[]
    if emit:
        for h in range(s):
            for i in range(M[h]):
                xx=np.zeros(A,dtype=np.int64);xx[2*h:2*h+2]=[1,tt[h][i]]
                for g,vv in V[h].items():xx[2*g:2*g+2]=17*vv[i]%P
                raw.append([xx.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,{'shape':[A,B,C],'owners':raw} if emit else None

if __name__=='__main__':
    # first two have multi-marker and truly rectangular quotient respectively
    cases=[(16,17,33,None),(28,6,58,None),(44,19,66,3)]
    if "--large" in sys.argv: cases.append((46,36,83,4))
    raw=[]
    for A,B,C,v in cases:
        for a in range(8):
            z=verify_graph(A,B,C,2026121544+a,v,A*B*C<12000)
            if z:break
        assert z,(A,B,C)
        print('genuine cluster rank and all high ordinary targets',A,B,C,multi(A,B,C,v),z[0],'retries',a,flush=True)
        if z[1]:
            raw.append(z[1]);(Path(__file__).parent/'literal.json').write_text(json.dumps(raw,separators=(',',':')))
    (Path(__file__).parent/'literal.json').write_text(json.dumps(raw,separators=(',',':')))
    for w in raw:verify(w)
    print('PASS',flush=True)

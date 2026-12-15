from local_split import *
from gates import tagged
def check_tagged(A,B,C,seed,emit=False):
    R,m,q,K,j,H,e,G,v,d,r,x,p=tagged(A,B,C)
    s=A//2;M=[m]*j+[m+1]*q;D=[u-B for u in M];Ks=[2*B-u for u in M]
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(B,u),dtype=np.int64) for u in M];tt=[np.arange(1,u+1) for u in M]
    Z=[rng.integers(P,size=(u,C),dtype=np.int64) for u in M];Ws=[kernel(y) for y in Y];Q=[quotient_from(y,t) for y,t in zip(Y,tt)];S=[kernel(z) for z in Z]
    send=[[] for _ in M];at=j
    for g in range(j):
        for h in range(at,at+H):send[h]=[g]
        at+=H
    clusters=[list(range(g,min(g+v,j))) for g in range(0,j,v)]
    for cl in clusters:send[at]=cl;at+=1
    assert at<=s
    V=[{g:rng.integers(P,size=(M[h],2),dtype=np.int64) for g in gs} for h,gs in enumerate(send)]
    checks=0;ded={}
    for h,gs in enumerate(send):
        if len(gs)<2:continue
        u=len(gs);size=u*p;W=Ws[h];assert size<=D[h]
        H0=W[:size]
        piv=rank_reduce(H0)[2]
        if len(piv)!=size:return
        Z0=np.zeros((D[h],size),dtype=np.int64);Z0[piv]=inv(H0[:,piv])
        J=W@Z0%P;assert np.array_equal(J[:size],np.eye(size,dtype=np.int64))
        for a,g in enumerate(gs):
            V[h][g][:]=0;V[h][g][a*p:(a+1)*p,0]=1
        for a,g in enumerate(gs):
            w=J[:,a*p:(a+1)*p].sum(axis=1).reshape(-1,1)%P
            sel=range(size,size+r);assert size+r<=M[h]
            for i in sel:
                for g2 in gs:
                    vv=partial(Y[h],tt[h],w,np.eye(1,dtype=np.int64),Q[g2],V[h][g2],i)[2]
                    if g2!=g:assert not np.any(vv);checks+=1
                    else:ded.setdefault(g,[]).append(np.outer(vv,Z[h][i]@S[g]%P).ravel()%P)
    ranks=[]
    for g in range(s):
        rows=[]
        for h in range(s):
            if h==g:continue
            for i in range(M[h]):
                rows.extend(np.outer(a@Y[h][:,i]%P,Z[h][i]@S[g]%P).ravel()%P for a in Q[g])
                if send[h]==[g]:
                    vv=partial(Y[h],tt[h],Ws[h],np.eye(D[h],dtype=np.int64),Q[g],V[h][g],i)[2:]
                    rows.extend(np.outer(a,Z[h][i]@S[g]%P).ravel()%P for a in vv)
        rows.extend(ded.get(g,[]));rk=rank(rows)
        if rk!=Ks[g]*S[g].shape[1]:return
        ranks.append(int(rk))
    raw=[]
    if emit:
        for h in range(s):
            for i in range(M[h]):
                xx=np.zeros(A,dtype=np.int64);xx[2*h:2*h+2]=[1,tt[h][i]]
                for g,vv in V[h].items():xx[2*g:2*g+2]=17*vv[i]%P
                raw.append([xx.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,checks,{'shape':[A,B,C],'owners':raw} if emit else None
if __name__=='__main__':
    own=[]
    for A,B,C in [(10,5,24),(64,7,162)]:
        for a in range(10):
            z=check_tagged(A,B,C,44+a,A*B*C<5000)
            if z:break
        assert z
        print('tagged actual all target ranks',A,B,C,tagged(A,B,C),z[:2],'retry',a,flush=True)
        if z[2]:own.append(z[2])
    Path(__file__).with_name('literal_tagged.json').write_text(json.dumps(own,separators=(',',':')))
    for w in own:verify(w)
    print('PASS',flush=True)

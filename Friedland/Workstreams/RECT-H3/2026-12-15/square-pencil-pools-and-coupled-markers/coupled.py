from check import *

def block_sample(seed):
    rng=np.random.default_rng(seed);B=5;M=6
    own=rng.integers(P,size=(B,B),dtype=np.int64);tot=np.arange(1,B+1);Q=quotient_from(own,tot)
    if rank(own)!=B:return
    Q1,Q2=Q;oth=rng.integers(P,size=(B,B),dtype=np.int64)
    Y=rng.integers(P,size=(B,M),dtype=np.int64);t=np.arange(1,M+1);W=kernel(Y)
    if W.shape!=(M,1):return
    Z=rng.integers(P,size=(M,B),dtype=np.int64);V=rng.integers(P,size=(M,2),dtype=np.int64)
    rows=[]
    for i in range(B):
        rows.extend(np.outer(pp@oth[:,i]%P,np.eye(B,dtype=np.int64)[i]).ravel()%P for pp in Q)
    for i in range(M):
        rows.extend(np.outer(pp@Y[:,i]%P,Z[i]).ravel()%P for pp in Q)
    assert len(rows)==22
    if rank(rows)!=22:return
    ders=[np.outer(partial(Y,t,W,np.eye(1,dtype=np.int64),Q,V,i)[2],Z[i]).ravel()%P for i in range(M)]
    # prove a fixed tiny block, symmetry transfers to any selected triple; test all as bonus.
    rt=[rank(rows+[ders[i] for i in I]) for I in combinations(range(M),3)]
    if min(rt)!=25:return
    return {'own_y':own.tolist(),'own_t':tot.tolist(),'other_y':oth.tolist(),'shared_y':Y.tolist(),'shared_t':t.tolist(),'shared_z':Z.tolist(),'partial':V.tolist(),'ranks':rt,'ordinary_rank':22}

def verify_odd(s,seed,emit=True):
    assert s>=3 and s%2
    h=(s-1)//2;A=2*s;B=5;C=3*s+1;R=6*s-2;M=[5,5]+[6]*(s-2)
    rng=np.random.default_rng(seed);Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y]
    p=[None,None,None]+[0]*(h-1)+[1]*(h-1);assert len(p)==s
    V=[rng.integers(P,size=(z,2),dtype=np.int64) for z in M]
    V0=rng.integers(P,size=(6,2),dtype=np.int64);V1=rng.integers(P,size=(6,2),dtype=np.int64)
    # proof specialization U0,U1 of length 5 and common complement.
    Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M]
    Z[0][:]=0;Z[0][:,:5]=np.eye(5,dtype=np.int64);Z[1][:]=0;Z[1][:,5:10]=np.eye(5,dtype=np.int64)
    Z[2][:,10:]=0
    for g in range(3,s):Z[g][:,:10]=0
    base=[[],[]];der=[[],[]];comp=[]
    for g in (0,1):
        local=slice(5,10) if g==0 else slice(0,5)
        for i in range(5):base[g].extend(np.outer(p0@Y[1-g][:,i]%P,Z[1-g][i,local]).ravel()%P for p0 in Q[g])
        for i in range(6):
            rows=partial(Y[2],t[2],W[2],np.eye(1,dtype=np.int64),Q[g],V0 if g==0 else V1,i)
            base[g].extend(np.outer(v,Z[2][i,local]).ravel()%P for v in rows[:2])
            der[g].append(np.outer(rows[2],Z[2][i,local]).ravel()%P)
        if rank(base[g])!=22 or rank(base[g]+der[g][3*g:3*g+3])!=25:return
        # exact comp block
        if C==10:comp.append(0);continue
        rr=[]
        for hh in range(3,s):
            for i in range(6):
                vs=partial(Y[hh],t[hh],W[hh],np.eye(1,dtype=np.int64),Q[g],V[hh],i) if p[hh]==g else [pp@Y[hh][:,i]%P for pp in Q[g]]
                rr.extend(np.outer(v,Z[hh][i,10:]).ravel()%P for v in vs)
        if rank(rr)!=5*(C-10):return
        comp.append(rank(rr))
    # direct coupled normalized matrix after ordinary rows. Scale projections independently.
    N=[kernel(np.array(b)) for b in base]
    DD=[np.stack(der[g])@N[g]%P for g in (0,1)]
    mixed=None
    for eps in [2,3,5,7,11,13,17]:
        D0=DD[0].copy();D1=DD[1].copy();D0[3:]=D0[3:]*eps%P;D1[:3]=D1[:3]*eps%P
        mix=np.concatenate((D0,D1),axis=1)
        if rank(mix)==6:mixed=eps;break
    if mixed is None:return
    # generic original third factors for actual literal witness (not special proof block).
    if not emit:return comp,mixed,None
    Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M]
    O=[]
    for g in range(s):
        for i in range(M[g]):
            x=np.zeros(A,dtype=np.int64);x[2*g:2*g+2]=[1,t[g][i]]
            if g==2:x[:2]=17*V0[i]%P;x[2:4]=17*V1[i]%P
            elif p[g] is not None:x[2*p[g]:2*p[g]+2]=17*V[g][i]%P
            O.append([x.tolist(),Y[g][:,i].tolist(),Z[g][i].tolist()])
    return comp,mixed,{'shape':[A,B,C],'owners':O}

if __name__=='__main__':
    for i in range(50):
        sample=block_sample(20261215+i)
        if sample:break
    assert sample
    Path(__file__).with_name('coupled_block.json').write_text(json.dumps(sample,separators=(',',':')))
    print('literal 5x5 coupled block: ordinary rank',sample['ordinary_rank'],'all 20 triple ranks',sample['ranks'],'retry',i,flush=True)
    own=[]
    for s in (3,5,7,9,11,15):
        for z in range(20):
            v=verify_odd(s,20261215+100*z,s<=9)
            if v:break
        assert v,s;comp,eps,w=v;print('odd two-low coupled exact blocks',s,comp,'shared 6x6 rank 6, epsilon',eps,'retry',z,flush=True)
        if w:own.append(w)
    Path(__file__).with_name('literal_coupled.json').write_text(json.dumps(own,separators=(',',':')))
    for w in own:verify(w)
    print('PASS',flush=True)

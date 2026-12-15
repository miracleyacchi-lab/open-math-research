import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g43'),str(base/'../rectangular-diagonal-pools-and-pair-splits')]
from check import *
from collections import Counter

def cov_pencil(B,K,k,rng,mode):
    J=B-K;a,b=(K,0) if mode=='extra' else (0,1)
    extra=list(range(K+(mode=='extra'),B))
    assert k-2<=len(extra)
    ret=[np.zeros((k,B),dtype=np.int64) for _ in range(2)]
    ret[0][0,a]=1;ret[1][1,b]=1
    if k>2:
        Q=quotient(len(extra),2*len(extra)-(k-2),rng)
        ret[0][2:,extra]=Q[0];ret[1][2:,extra]=Q[1]
    # Explicit radial realization of two common coordinates + zero axes + tag quotient.
    rad=[];I=np.eye(B,dtype=np.int64);zero=np.zeros(B,dtype=np.int64)
    rad.extend([np.r_[zero,I[a]],np.r_[I[b],zero]])
    for i in range(B):
        if i not in extra and i not in (a,b):
            rad.extend([np.r_[I[i],zero],np.r_[zero,I[i]]])
    if extra:
        if k>2:
            local=kernel(np.hstack(Q)).T
        else:local=np.eye(2*len(extra),dtype=np.int64)
        # quotient() generated Q as annihilator of actual radial products,
        # local kernel here only checks their combined span dimension.
        for v in local:
            z=np.zeros(2*B,dtype=np.int64);z[extra]=v[:len(extra)];z[[B+i for i in extra]]=v[len(extra):];rad.append(z)
    assert rank(rad)==2*B-k
    assert not np.any(np.array(rad)@np.hstack(ret).T%P)
    return tuple(ret)

def run(B,m,Mg,cfg,mode,seed,ts):
    rng=np.random.default_rng(seed);K=2*B-Mg;Q=diag_pencil(B,K,rng);J=B-K
    fids=sorted({x for M,n,ff in cfg for x in ff})
    fdict={f:m+(f%2) for f in fids}
    shared={f for f in fids if sum(f in ff for _,_,ff in cfg)>=2}
    assert shared
    F={f:cov_pencil(B,K,2*B-fdict[f],rng,mode) if f in shared else quotient(B,fdict[f],rng) for f in fids}
    costs=[sum(2*B-fdict[f]-2 for f in ff) for _,_,ff in cfg]
    dh=[M-B-c for (M,n,ff),c in zip(cfg,costs)]
    d=[min(x+2,K) for x in dh];caps=[n*x for (_,n,_),x in zip(cfg,d)]
    lams=[c//K for c in caps];rems=[c%K for c in caps];T=sum(rems)
    assert all(x>=1 for x in dh)
    assert all(c<=J-(mode=='extra') for c in costs)
    t=ts or max(1,(T+K-1)//K);L=sum(lams)+t
    good=[h for h,(r,dd) in enumerate(zip(rems,d)) if r and (mode=='extra' or r>=dd)]
    first=min(t,max(0,T-(K-1)*t))
    if mode=='active' and len(good)<first: return 'skip'
    choose=set(good[:first]);cursor=0;sets=[]
    for h,r in enumerate(rems):
        rr=r-(h in choose)
        I=[1+(cursor+j)%(K-1) for j in range(rr)];cursor+=rr
        if h in choose:I.insert(0,0)
        assert len(I)==r and len(set(I))==r
        sets.append(I)
    WH=rng.integers(P,size=(len(cfg),t),dtype=np.int64);off=co=0;raw=[];limits=[]
    for h,((M,n,ff),lam,r,c,Ic) in enumerate(zip(cfg,lams,rems,caps,sets)):
        Y=rng.integers(P,size=(B,M),dtype=np.int64);tt=np.arange(1,M+1);W=kernel(Y);Qm=Y@(tt[:,None]*W)%P
        V=rng.integers(P,size=(M,2),dtype=np.int64);Z=rng.integers(P,size=(M,lam+1),dtype=np.int64);I=rng.choice(M,n,replace=False);fq=[F[f] for f in ff]
        Js=[norm_one(Y,tt,W,Qm,fq,i) for i in I]
        if any(xx is None for xx in Js):return
        vs=[partial(Y,tt,W,xx,Q,V,i) for i,xx in zip(I,Js)]
        pr=np.vstack([np.outer(x,Z[i,:lam]).ravel() for i,rr in zip(I,vs) for x in rr])%P
        ex=np.vstack([x*Z[i,-1] for i,rr in zip(I,vs) for x in rr])%P
        if rank(pr)!=K*lam or rank(np.concatenate((pr,ex),axis=1))!=c:return
        if r:
            E=kernel(pr.T).T@ex%P
            if rank(E[:,Ic])!=r:return
            # Check multiple projections (including both kinds when proof permits).
            for z in range(min(8,K)):
                test=[(z+j)%K for j in range(r)]
                if mode=='active' and r<d[h] and 0 in test:continue
                if rank(E[:,test])!=r:return
                co+=1
            limits.extend(np.outer(np.eye(K,dtype=np.int64)[k],WH[h]).ravel() for k in Ic)
        raw.append((Y,tt,W,V,Z,I,Js,fq,ff,vs,Ic,off,lam,WH[h]));off+=lam
    if T and rank(limits)!=min(T,K*t):return
    expected=min(sum(caps),K*L)
    for eps in [2,3,5,7,11,13]:
        rows=[]
        for Y,tt,W,V,Z,I,Js,fq,ff,vs,Ic,off,lam,sh in raw:
            S=np.diag([1 if k in Ic or k>=K else eps for k in range(B)]) if Ic else np.eye(B,dtype=np.int64);U=S[:K,:K];Si=inv(S)
            Y2=S@Y%P;Qm2=Y2@(tt[:,None]*W)%P
            fq2=[]
            for f,fp in zip(ff,fq):
                if f in shared:
                    Tm=np.eye(fp[0].shape[0],dtype=np.int64)
                    aa,bb=(K,0) if mode=='extra' else (0,1)
                    Tm[0,0]=S[aa,aa];Tm[1,1]=S[bb,bb]
                    assert all(np.array_equal(q@S%P,Tm@q%P) for q in fp)
                    fq2.append(fp)
                else:fq2.append(tuple(q@Si%P for q in fp))
            for i,jj,v in zip(I,Js,vs):
                j2=norm_one(Y2,tt,W,Qm2,fq2,i);assert np.array_equal(j2,jj)
                v2=partial(Y2,tt,W,j2,Q,V,i);assert np.array_equal(v2,v@U.T%P)
                z=np.zeros(L,dtype=np.int64);z[off:off+lam]=Z[i,:lam];z[sum(lams):]=Z[i,-1]*sh%P
                rows.extend(np.outer(x,z).ravel()%P for x in v2)
        if rank(rows)==expected:return expected,co,first,sum(r and r<dd for r,dd in zip(rems,d)),sum(c==J for c in costs)
    return

if __name__=='__main__':
    rng=np.random.default_rng(2026121544);co=Counter();retry=0
    for mode in ('extra','active'):
      for K in range(4,15):
       for numfull in (1,2,3):
        fids=tuple(range(numfull))
        cost=sum(K-2-(i%2) for i in fids);J=cost+(mode=='extra');B=K+J;m=2*B-K
        if B>42:continue
        for test in range(3):
         cfg=[(m+1,max(1,m-h-test),fids) for h in range(3)]
         c=sum(n*min(M-B-cost+2,K)%K for M,n,_ in cfg)
         if not c:continue
         for a in range(12):
            z=run(B,m,m,cfg,mode,int(rng.integers(2**31)),0)
            if z:break
            retry+=1
         assert z,(mode,K,numfull,cfg)
         if z=='skip':co['skip']+=1;continue
         co[mode]+=1;co['minors']+=z[1];co['first_axis_incidence']+=z[2];co['small_remainders']+=z[3];co['saturation_donors']+=z[4]
    print('covariant exact pools',dict(co),'retries',retry,flush=True)

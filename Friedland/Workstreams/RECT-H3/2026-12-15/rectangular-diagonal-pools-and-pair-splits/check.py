import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../subset-pools-supported-markers-and-line')]
import importlib.util
p=next(p for p in [base/'../h3_g41/check.py',base/'../subset-pools-supported-markers-and-line/check.py'] if p.exists())
spec=importlib.util.spec_from_file_location("g41check",p);g41=importlib.util.module_from_spec(spec);sys.modules["g41check"]=g41;spec.loader.exec_module(g41)
from g41check import *
sys.path.insert(0,str(base))
from itertools import combinations
from collections import Counter

def diag_pencil(B,K,rng):
    al=rng.choice(np.arange(1,P),K,replace=False)
    Q1=np.zeros((K,B),dtype=np.int64);Q1[:,:K]=np.eye(K,dtype=np.int64);Q2=al[:,None]*Q1%P
    # literal radial kernel, K eigenvectors and two slopes per extra basis vector
    y=[];t=[]
    for k in range(K):
        y.append(np.eye(B,dtype=np.int64)[k]);t.append(-pow(int(al[k]),-1,P)%P)
    used=set(t);it=iter([v for v in range(1,P) if v not in used])
    for k in range(K,B):
        for _ in range(2):y.append(np.eye(B,dtype=np.int64)[k]);t.append(next(it))
    q=quotient_from(np.stack(y,axis=1),np.array(t))
    assert rank(np.vstack([np.hstack(q),np.hstack((Q1,Q2))]))==K
    return Q1,Q2

def shared_pencil(B,K,ids,rng):
    # pure extra-axis pencil, including two common axes K,K+1
    ss=[K,K+1]+list(ids)
    Q1=np.eye(B,dtype=np.int64)[ss,:];al=rng.choice(np.arange(1,P),len(ss),replace=False)
    return Q1,al[:,None]*Q1%P

def single(B,M,K,full,l,n,seed,shared=False):
    rng=np.random.default_rng(seed);Q=diag_pencil(B,K,rng)
    f=sum(2*B-z-2 for z in full);D=M-B;d=min(D-f+2,K)
    fq=[];cursor=K+2
    for z in full:
        k=2*B-z
        if shared:
            fq.append(shared_pencil(B,K,range(cursor,cursor+k-2),rng));cursor+=k-2
        else:fq.append(quotient(B,z,rng))
    Y=rng.integers(P,size=(B,M),dtype=np.int64);t=np.arange(1,M+1);W=kernel(Y);Qm=Y@(t[:,None]*W)%P
    V=rng.integers(P,size=(M,2),dtype=np.int64);Z=rng.integers(P,size=(M,l),dtype=np.int64);I=rng.choice(M,n,replace=False)
    vs=[]
    for i in I:
        J=norm_one(Y,t,W,Qm,fq,i)
        if J is None:return
        vs.extend(np.outer(v,Z[i]).ravel()%P for v in partial(Y,t,W,J,Q,V,i))
    return rank(vs)==min(n*d,K*l)

def test_single():
    rng=np.random.default_rng(2026121543);co=Counter();retry=0
    for B in (5,6,7,8,10,12,15,20,25):
        for m in range(B,2*B-2):
            for M,Mg in ((m,m),(m,m+1),(m+1,m),(m+1,m+1)):
                K=2*B-Mg;D=M-B
                for w in (0,1,2):
                    full=tuple(m+(i%2) for i in range(w));f=sum(2*B-z-2 for z in full)
                    if f>D:continue
                    for shared in (False,True) if w and f<=B-K-2 else (False,):
                        n=int(rng.integers(1,M+1));l=int(rng.integers(1,M+2));d=min(D-f+2,K)
                        for a in range(12):
                            ok=single(B,M,K,full,l,n,int(rng.integers(2**31)),shared)
                            if ok:break
                            retry+=1
                        assert ok,(B,M,K,full,n,l,shared)
                        co['single']+=1;co['shared']+=shared;co['small_middle']+=B<2*K;co['nonzero_full']+=bool(w);co['under']+=n*d<K*l
    print('fixed diagonal rectangular pencil selected ranks',dict(co),'retries',retry,flush=True)

def pool(B,m,Mg,cfg,shared_t,seed,shared=False):
    # cfg is list (M,n,full_ids); full IDs carry owner sizes in fdict
    rng=np.random.default_rng(seed);K=2*B-Mg;Q=diag_pencil(B,K,rng)
    fids=sorted({x for M,n,ff in cfg for x in ff})
    fdict={f:m+(f%2) for f in fids}
    F={};cursor=K+2;shared_ids={f for f in fids if sum(f in ff for _,_,ff in cfg)>=2}
    for f in fids:
        k=2*B-fdict[f]
        if shared and f in shared_ids:
            if shared==2:
                F[f]=tuple(np.concatenate((np.zeros((k,K),dtype=np.int64),rng.integers(P,size=(k,B-K),dtype=np.int64)),axis=1) for _ in range(2))
            else:
                F[f]=shared_pencil(B,K,range(cursor,cursor+k-2),rng);cursor+=k-2
        else:F[f]=quotient(B,fdict[f],rng)
    caps=[n*min(M-B-sum(2*B-fdict[f]-2 for f in ff)+2,K) for M,n,ff in cfg]
    lams=[c//K for c in caps];rems=[c%K for c in caps];L=sum(lams)+shared_t
    WH=rng.integers(P,size=(len(cfg),shared_t),dtype=np.int64);off=cur=0;raw=[];limit=[];co=0
    for h,((M,n,ff),lam,r,c) in enumerate(zip(cfg,lams,rems,caps)):
        Y=rng.integers(P,size=(B,M),dtype=np.int64);t=np.arange(1,M+1);W=kernel(Y);Qm=Y@(t[:,None]*W)%P
        V=rng.integers(P,size=(M,2),dtype=np.int64);Z=rng.integers(P,size=(M,lam+1),dtype=np.int64);I=rng.choice(M,n,replace=False);fq=[F[f] for f in ff]
        Js=[norm_one(Y,t,W,Qm,fq,i) for i in I]
        if any(jj is None for jj in Js):return
        vs=[partial(Y,t,W,jj,Q,V,i) for i,jj in zip(I,Js)]
        pr=np.vstack([np.outer(v,Z[i,:lam]).ravel() for i,rr in zip(I,vs) for v in rr])%P
        ex=np.vstack([v*Z[i,-1] for i,rr in zip(I,vs) for v in rr])%P
        if rank(pr)!=K*lam or rank(np.concatenate((pr,ex),axis=1))!=c:return
        coords=[]
        if r:
            E=kernel(pr.T).T@ex%P
            if rank(E)!=r:return
            coords=[(cur+j)%K for j in range(r)];cur+=r
            if rank(E[:,coords])!=r:return
            for off0 in range(min(K,5)):
                sel=[(off0+j)%K for j in range(r)]
                if rank(E[:,sel])!=r:return
                co+=1
            limit.extend(np.outer(np.eye(K,dtype=np.int64)[k],WH[h]).ravel() for k in coords)
        raw.append((Y,t,W,V,Z,I,Js,fq,ff,vs,coords,off,lam,WH[h]));off+=lam
    er=min(sum(rems),K*shared_t)
    if er and rank(limit)!=er:return
    expected=min(sum(caps),K*L)
    for eps in (2,3,5,7,11,13,17,29):
        rows=[]
        for Y,t,W,V,Z,I,Js,fq,ff,vs,coords,off,lam,sh in raw:
            S=np.diag([1 if k in coords or k>=K else eps for k in range(B)]) if coords else np.eye(B,dtype=np.int64)
            U=S[:K,:K];assert all(np.array_equal(q@S%P,U@q%P) for q in Q)
            Y2=S@Y%P;assert np.array_equal(kernel(Y2),W);Qm2=Y2@(t[:,None]*W)%P
            Si=inv(S);fq2=[]
            for f,fp in zip(ff,fq):
                if shared and f in shared_ids:
                    assert all(np.array_equal(qq@S%P,qq) for qq in fp);fq2.append(fp)
                else:fq2.append(tuple(qq@Si%P for qq in fp))
            for i,jj,v0 in zip(I,Js,vs):
                j2=norm_one(Y2,t,W,Qm2,fq2,i);assert np.array_equal(j2,jj)
                v1=partial(Y2,t,W,j2,Q,V,i);assert np.array_equal(v1,v0@U.T%P)
                z=np.zeros(L,dtype=np.int64);z[off:off+lam]=Z[i,:lam];z[sum(lams):]=Z[i,-1]*sh%P
                rows.extend(np.outer(v,z).ravel()%P for v in v1)
        if rank(rows)==expected:return expected,co,eps
    return

def test_pool():
    rng=np.random.default_rng(2026121544);co=Counter();retry=0
    # no shared; choose distinct dummy full receiver ids each donor
    specs=[]
    for B in range(6,17):
        for m in range(B+1,2*B-2):
            K=2*B-m
            if not 3<=K<B:continue
            N=int(rng.integers(2,5));cfg=[];fidx=0
            for h in range(N):
                M=m+int(rng.integers(0,2));n=int(rng.integers(1,M+1));ff=[]
                if M-B>=K-2 and h%2:ff=[fidx];fidx+=2
                cfg.append((M,n,tuple(ff)))
            specs.append((B,m,m,cfg,False))
    # shared actual pencils, both low/high full recipients; choose fractions explicitly
    for B,K,Mg in [(15,8,22),(20,9,31),(19,8,30),(24,10,38),(30,13,47),(33,14,52)]:
        m=Mg;J=B-K;f=K-3
        if f>J-2:continue
        cfg=[(m+1,m-h,(1,)) for h in range(3)]
        specs.append((B,m,Mg,cfg,True))
    specs.append((30,52,52,[(53,52-h,(1,3,5,7)) for h in range(3)],True))
    specs.append((22,37,37,[(38,37-h,(1,3,5)) for h in range(3)],True))
    specs.append((15,22,22,[(23,22-h,(1,)) for h in range(3)],2))
    specs.append((30,52,52,[(53,52-h,(1,3,5,7)) for h in range(3)],2))
    # independent shared pencil realizations with full-recipient overlaps: union cost exceeds J-2.
    specs.append((30,52,52,[(53,52,(1,3,5,11)),(53,51,(1,3,7,13)),(53,50,(5,7,9,15)),(53,49,(5,7,9,17))],2))
    for B,m,Mg,cfg,sh in specs:
        K=2*B-Mg;cs=[n*min(M-B-sum(2*B-(m+f%2)-2 for f in ff)+2,K) for M,n,ff in cfg]
        r=sum(x%K for x in cs)
        if r==0:continue
        t=max(1,(r+K-1)//K)
        for a in range(15):
            z=pool(B,m,Mg,cfg,t,int(rng.integers(2**31)),sh)
            if z:break
            retry+=1
        assert z,(B,m,cfg,t,sh)
        co['pools']+=1;co['shared']+=bool(sh);co['generic_shared']+=sh==2;co['minors']+=z[1];co['small_middle']+=B<2*K
    print('actual rectangular diagonal torus pool ranks',dict(co),'retries',retry,flush=True)

if __name__=='__main__':
    test_single();test_pool();print('PASS',flush=True)

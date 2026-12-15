import sys
sys.path.insert(0,'../h3_g39');sys.path.insert(0,'../multi-donor-chunks-and-full-windows')
from local import kernel,quotient
from literal import rank_reduce,P,verify
import numpy as np,json
from pathlib import Path
from collections import Counter
from improved import details
from markers import markgate

def rank(a):return rank_reduce(a)[0]
def inv(a):
    a=np.asarray(a,dtype=np.int64)%P;n=a.shape[0];assert a.shape==(n,n)
    r,R,p=rank_reduce(np.concatenate((a,np.eye(n,dtype=np.int64)),axis=1),True)
    assert p[:n]==list(range(n));return R[:n,n:]
def completion(cols,n):
    # basis completion of independent column vectors
    cols=np.asarray(cols,dtype=np.int64).reshape(n,-1);d=cols.shape[1];assert rank(cols)==d
    joined=np.concatenate((cols,np.eye(n,dtype=np.int64)),axis=1)
    r,_,p=rank_reduce(joined);assert r==n
    return joined[:,p]
def quotient_from(Y,t):
    Q=kernel(np.concatenate((Y.T,t[:,None]*Y.T%P),axis=1))
    return Q[:Y.shape[0]].T,Q[Y.shape[0]:].T

def norm_one(Y,t,W,Qm,fq,i):
    chunks=[];D=W.shape[1];f=0
    for p1,p2 in fq:
        k=p1.shape[0];ords=np.stack((p1@Y[:,i]%P,p2@Y[:,i]%P));U=kernel(ords)
        if U.shape!=(k,k-2):return
        chunks.append(Qm.T@p1.T@U%P);f+=k-2
    H=np.concatenate(chunks,axis=1) if chunks else np.zeros((D,0),dtype=np.int64)
    J=kernel(H.T)
    if J.shape!=(D,D-f):return
    return J

def partial(Y,t,W,J,Q,V,i):
    M=Y.shape[1];p1,p2=Q;coeff=np.zeros((M,2),dtype=np.int64)
    for j in range(M):
        if i!=j:coeff[j]=(V[j]-V[i])*pow(int(t[j]-t[i])%P,-1,P)%P
    base=(p1@(Y@(coeff[:,0,None]*W%P)%P)+p2@(Y@(coeff[:,1,None]*W%P)%P))%P
    return np.vstack((p1@Y[:,i]%P,p2@Y[:,i]%P,(base@J%P).T))

def subset_sample(B,Mh,Mg,full,l,n,seed):
    rng=np.random.default_rng(seed);K=2*B-Mg;D=Mh-B;f=sum(2*B-z-2 for z in full);d=min(D-f+2,K)
    Q=quotient(B,Mg,rng);fq=[quotient(B,z,rng) for z in full]
    Y=rng.integers(P,size=(B,Mh),dtype=np.int64);t=np.arange(1,Mh+1);W=kernel(Y);Qm=Y@(t[:,None]*W)%P
    if W.shape!=(Mh,D):return False
    V=rng.integers(P,size=(Mh,2),dtype=np.int64);Z=rng.integers(P,size=(Mh,l),dtype=np.int64)
    I=rng.choice(Mh,n,replace=False);rows=[]
    for i in I:
        J=norm_one(Y,t,W,Qm,fq,i)
        if J is None:return False
        rows.extend(np.outer(v,Z[i]).ravel()%P for v in partial(Y,t,W,J,Q,V,i))
    return rank(rows)==min(n*d,K*l)

def test_subset():
    rng=np.random.default_rng(20261215);co=Counter();fails=0
    for B in (5,6,8,10,13,17,21,28):
        for m in range(B,2*B-2):
            for Mh,Mg in ((m,m+1),(m+1,m),(m,m)):
                D=Mh-B;K=2*B-Mg
                for w in (0,1,2):
                    full=tuple(m+(i%2) for i in range(w));f=sum(2*B-z-2 for z in full)
                    if f>D:continue
                    for n in (1,Mh//2,Mh-1):
                        l=int(rng.integers(1,Mh+3));d=min(D-f+2,K);ok=False
                        for j in range(8):
                            try:ok=subset_sample(B,Mh,Mg,full,l,n,int(rng.integers(2**31)))
                            except AssertionError:ok=False
                            if ok:break
                            fails+=1
                        assert ok,(B,Mh,Mg,full,l,n)
                        co['subset']+=1;co['overfull']+=int(n*d>=K*l);co['full-normalized']+=bool(w)
    print('genuine selected-label rank tests',dict(co),'retries',fails,flush=True)

def test_pool(K,B,full_count,shared_count,a,num,tlen,seed):
    rng=np.random.default_rng(seed);Mg=2*B-K;Mh=Mg-1;D=Mh-B;f=full_count*(K-2);d=min(D-f+2,K);c=a*d;lam,rem=divmod(c,K);assert rem>0 and d<K and B>=2*(K+shared_count*K)
    Q=quotient(B,Mg,rng);shared=[quotient(B,Mg,rng) for _ in range(shared_count)];stk=np.vstack([*Q,*[v for f in shared for v in f]])
    # Construct a right inverse of the stack (surjective), extend to V basis.
    sr=rank_reduce(stk);assert sr[0]==stk.shape[0];piv=sr[2];R0=np.zeros((B,stk.shape[0]),dtype=np.int64);R0[piv,:]=inv(stk[:,piv]);E=np.column_stack((R0,kernel(stk)));Ei=inv(E)
    common=rng.integers(P,size=(num,tlen),dtype=np.int64);fullrows=[];cursor=0
    for h in range(num):
        private=[quotient(B,Mg,rng) for _ in range(full_count-shared_count)];fq=shared+private
        Y=rng.integers(P,size=(B,Mh),dtype=np.int64);t=np.arange(1,Mh+1);W=kernel(Y);Qm=Y@(t[:,None]*W)%P;V=rng.integers(P,size=(Mh,2),dtype=np.int64);Z=rng.integers(P,size=(Mh,lam+1),dtype=np.int64);I=rng.choice(Mh,a,replace=False)
        Js=[norm_one(Y,t,W,Qm,fq,i) for i in I];assert all(j is not None for j in Js)
        vs=[partial(Y,t,W,J,Q,V,i) for i,J in zip(I,Js)]
        priv=np.vstack([np.outer(v,Z[i,:lam]).ravel() for i,rr in zip(I,vs) for v in rr])%P
        extra=np.vstack([v*Z[i,-1] for i,rr in zip(I,vs) for v in rr])%P
        assert rank(priv)==K*lam and rank(np.concatenate((priv,extra),axis=1))==c
        Eres=kernel(priv.T).T@extra%P;assert rank(Eres)==rem
        basis=completion(Eres.T,K);coords=[(cursor+j)%K for j in range(rem)];cursor+=rem
        dest=completion(np.eye(K,dtype=np.int64)[:,coords],K);U=dest@inv(basis)%P
        block=np.eye(B,dtype=np.int64);block[:K,:K]=U;block[K:2*K,K:2*K]=U
        S=E@block@Ei%P;Si=inv(S);assert all(np.array_equal(Qi@S%P,U@Qi%P) for Qi in Q)
        fq2=shared+[(x@Si%P,y@Si%P) for x,y in private];Y2=S@Y%P;Qm2=Y2@(t[:,None]*W)%P
        for i,J,rr in zip(I,Js,vs):
            J2=norm_one(Y2,t,W,Qm2,fq2,i);assert np.array_equal(J,J2)
            rr2=partial(Y2,t,W,J2,Q,V,i);assert np.array_equal(rr2,rr@U.T%P)
            z=np.zeros(num*lam+tlen,dtype=np.int64);z[h*lam:(h+1)*lam]=Z[i,:lam];z[num*lam:]=Z[i,-1]*common[h]%P
            fullrows.extend(np.outer(v,z).ravel()%P for v in rr2)
    rr=rank(fullrows);target=min(num*c,K*(num*lam+tlen));assert rr==target
    return (K,B,full_count,shared_count,a,num,tlen,lam,rem,rr,target)

def marker_verify(A,B,C,M,F,assign,seed,emit=False):
    rng=np.random.default_rng(seed);s=len(M);K=[2*B-z for z in M];D=[z-B for z in M]
    Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];Qm=[y@(tt[:,None]*w)%P for y,tt,w in zip(Y,t,W)]
    marks=[];rows=[[] for _ in M];checks=0
    for h in range(s):
        mks=[g for g,z in sorted(assign[h].items()) for _ in range(z)];marks.append(mks);j=len(mks);fq=[Q[f] for f in sorted(F[h])]
        assert j<=D[h]-sum(K[f]-2 for f in F[h])
        for i in range(M[h]):
            J=norm_one(Y[h],t[h],W[h],Qm[h],fq,i)
            if J is None:return
            if i<j or not j:continue
            H=(W[h]@J)%P;E=H[:j];rr,_,piv=rank_reduce(E)
            if rr!=j:return
            R=np.zeros((J.shape[1],j),dtype=np.int64);R[piv,:]=inv(E[:,piv]);w=H@R%P;assert np.array_equal(w[:j],np.eye(j,dtype=np.int64))
            # Explicit separated differences for every recipient (including zeros for other recipients).
            for g in set(mks):
                coeff=np.zeros(M[h],dtype=np.int64)
                for k,gg in enumerate(mks):
                    if gg==g:coeff[k]=pow(int(t[h][k]-t[h][i])%P,-1,P)
                mat=Q[g][0]@(Y[h]@(coeff[:,None]*w%P)%P)%P
                for a,gg in enumerate(mks):
                    expected=(Q[g][0]@Y[h][:,a]*coeff[a])%P if gg==g else np.zeros(K[g],dtype=np.int64)
                    assert np.array_equal(mat[:,a],expected);checks+=1
                    if gg==g:rows[g].append((expected,Z[h][i]))
    ranks=[]
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]];S=kernel(np.concatenate([Z[g]]+[Z[h] for h in fs],axis=0));l=S.shape[1]
        if not l:ranks.append((g,0,0));continue
        rr=[np.outer(v,z@S%P).ravel()%P for v,z in rows[g]]
        for h in range(s):
            if h==g or h in fs:continue
            for i in range(M[h]):
                for p in Q[g]:rr.append(np.outer(p@Y[h][:,i]%P,Z[h][i]@S%P).ravel()%P)
        v=rank(rr)
        if v!=K[g]*l:return
        ranks.append((g,v,K[g]*l))
    if emit:
        own=[]
        for h in range(s):
            for i in range(M[h]):
                x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,t[h][i]]
                for g in F[h]:x[2*g]=17*t[h][i]**2%P
                if i<len(marks[h]):x[2*marks[h][i]]=17*23%P
                own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
        return ranks,checks,{'shape':[A,B,C],'owners':own}
    return ranks,checks,None

if __name__=='__main__':
    test_subset()
    configs=[(5,10,1,0,8,3,2),(7,14,1,0,12,4,3),(9,18,1,0,26,3,2),(10,40,3,1,13,3,2),(12,48,3,1,15,3,2)]
    for i,c in enumerate(configs):
        ok=False
        for j in range(12):
            try:r=test_pool(*c,20261215+i+100*j);ok=True;break
            except AssertionError:pass
        assert ok,c;print('actual rotated-pool full-normalized rank',r,'retry',j,flush=True)
    cases=[(6,7,15,[8,8,9],[[],[],[]],[{1:1},{0:1},{0:1,1:1}]),(8,9,53,[14,14,14,15],[[1,2,3],[0,2,3],[3],[0,1,2]],[{},{},{0:2,1:2},{}]),(14,27,172,[44,44,44,44,44,44,45],[[1,2],[2,3],[3,4],[4,5],[5,6],[0,6],[0,1]],[{3:1},{0:1},{1:1},{2:1},{2:1,3:1},{4:2},{5:2}])]
    witnesses=[]
    for i,(A,B,C,M,F,ass) in enumerate(cases):
        F=[set(v) for v in F];assert markgate(A,B,C,M,F) is not None
        for j in range(12):
            res=marker_verify(A,B,C,M,F,ass,20261215+i+100*j,emit=i<2)
            if res:break
        assert res,(A,B,C);ranks,checks,owner=res;print('supported multi-target exact rows',A,B,C,ranks,'coordinate isolation tests',checks,'retry',j,flush=True)
        if owner:witnesses.append(owner)
    Path(__file__).with_name('literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:verify(w)
    print('PASS',flush=True)

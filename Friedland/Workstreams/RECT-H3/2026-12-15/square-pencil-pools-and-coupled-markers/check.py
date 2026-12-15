import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g41'),str(base/'../subset-pools-supported-markers-and-line')]
# load pinned G41 check with distinct module name; its own imports use pinned siblings.
import importlib.util
p=next(p for p in [base/'../h3_g41/check.py',base/'../subset-pools-supported-markers-and-line/check.py'] if p.exists())
spec=importlib.util.spec_from_file_location("g41check",p);g41=importlib.util.module_from_spec(spec);sys.modules["g41check"]=g41;spec.loader.exec_module(g41)
from g41check import *
sys.path.insert(0,str(base))
from gate import gate,matching,target_data,coverage
from square_family import star,newfamily
from itertools import combinations

def square_pool(B,configs,tlen,seed):
    # P1=I, P2 diagonal simple spectrum; actual square quotient realization:
    # own y_j=e_j, own slope -1/alpha_j. Check literal radial kernel.
    rng=np.random.default_rng(seed);K=B
    al=rng.choice(np.arange(1,P),B,replace=False);Q=(np.eye(B,dtype=np.int64),np.diag(al))
    own_t=np.array([(-pow(int(a),-1,P))%P for a in al]);assert np.all((1+own_t*al)%P==0)
    qs=quotient_from(np.eye(B,dtype=np.int64),own_t)
    assert rank(np.vstack((np.hstack(Q),np.hstack(qs))))==B
    caps=[n*min(M-B+2,K) for M,n in configs];lams=[c//K for c in caps];rems=[c%K for c in caps];off=0;cur=0
    shared=rng.integers(P,size=(len(configs),tlen),dtype=np.int64)
    total_l=sum(lams)+tlen;rows=[];limit=[];allminor=0;raw=[]
    for h,((M,n),lam,rem,c) in enumerate(zip(configs,lams,rems,caps)):
        Y=rng.integers(P,size=(B,M),dtype=np.int64);t=np.arange(1,M+1);W=kernel(Y)
        if W.shape!=(M,M-B):return
        V=rng.integers(P,size=(M,2),dtype=np.int64);Z=rng.integers(P,size=(M,lam+1),dtype=np.int64);I=rng.choice(M,n,replace=False)
        vs=[partial(Y,t,W,np.eye(M-B,dtype=np.int64),Q,V,i) for i in I]
        private=np.vstack([np.outer(v,Z[i,:lam]).ravel() for i,rr in zip(I,vs) for v in rr])%P
        extra=np.vstack([v*Z[i,-1] for i,rr in zip(I,vs) for v in rr])%P
        if rank(private)!=K*lam or rank(np.concatenate((private,extra),axis=1))!=c:return
        if rem:
            E=kernel(private.T).T@extra%P
            if rank(E)!=rem:return
            # All desired coordinate minors are nonzero generically; check cyclic selected and
            # several others, retry a rare GF1009 zero. 
            coords=[(cur+j)%K for j in range(rem)];cur+=rem
            if rank(E[:,coords])!=rem:return
            T=inv(E[:,coords])@E%P
            for j in range(min(6,K)):
                sel=[(j+a)%K for a in range(rem)]
                if rank(E[:,sel])!=rem:return
                allminor+=1
            if tlen:limit.extend(np.outer(np.eye(K,dtype=np.int64)[k],shared[h]).ravel() for k in coords)
            raw.append((Y,t,W,V,Z,I,vs,coords,off,lam,shared[h]))
        else:raw.append((Y,t,W,V,Z,I,vs,[],off,lam,shared[h]))
        off+=lam
    shared_rank=min(sum(rems),K*tlen)
    if tlen and rank(limit)!=shared_rank:return
    expected=min(sum(caps),K*total_l)
    assert K*sum(lams)+shared_rank==expected
    for eps in [2,3,5,7,11,17,29,41]:
        rows=[]
        for Y,t,W,V,Z,I,vs,coords,off,lam,sh in raw:
            S=np.diag([1 if k in coords else eps for k in range(K)]) if coords else np.eye(K,dtype=np.int64)
            assert np.array_equal(Q[0]@S%P,S@Q[0]%P) and np.array_equal(Q[1]@S%P,S@Q[1]%P)
            Y2=S@Y%P;assert np.array_equal(kernel(Y2),W)
            for i,v0 in zip(I,vs):
                v1=partial(Y2,t,W,np.eye(Y.shape[1]-B,dtype=np.int64),Q,V,i)
                assert np.array_equal(v1,v0@S%P)
                z=np.zeros(total_l,dtype=np.int64);z[off:off+lam]=Z[i,:lam]
                z[sum(lams):]=Z[i,-1]*sh%P
                rows.extend(np.outer(v,z).ravel()%P for v in v1)
        if rank(rows)==expected:return expected,allminor,eps,total_l,len(configs)
    return

def star_verify(A,B,C,seed,emit):
    R,j,H,delta,q=star(A,B,C,True);s=A//2;M=[B]*j+[B+1]*q;K=[2*B-v for v in M]
    p=[None]*s
    for g in range(j):
        for h in range(j+g*H,j+(g+1)*H):p[h]=g
    rng=np.random.default_rng(seed)
    Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];V=[rng.integers(P,size=(z,2),dtype=np.int64) for z in M]
    ranks=[]
    for g in range(s):
        S=kernel(Z[g]);l=S.shape[1];rr=[]
        for h in range(s):
            if h==g:continue
            for i in range(M[h]):
                v=partial(Y[h],t[h],W[h],np.eye(M[h]-B,dtype=np.int64),Q[g],V[h],i) if p[h]==g else [pp@Y[h][:,i]%P for pp in Q[g]]
                rr.extend(np.outer(vv,Z[h][i]@S%P).ravel()%P for vv in v)
        r=rank(rr)
        if r!=K[g]*l:return
        ranks.append((r,K[g]*l))
    own=[]
    if emit:
        for h in range(s):
            for i in range(M[h]):
                x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,t[h][i]]
                if p[h] is not None:x[2*p[h]:2*p[h]+2]=17*V[h][i]%P
                own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,{'shape':[A,B,C],'owners':own} if emit else None

def matching_check(A,B,C,M,F,ass,order=None):
    result=gate(A,B,C,M,[set(v) for v in F],ass,order=order);assert result
    old,cert,gaps=result;s=len(M);counts=[]
    for g,col in enumerate(cert):
        if col is None:continue
        K=2*B-M[g];l,ext,tagged,avail=target_data(M,F,ass,g,C,order)
        alloc=matching(K,l,ext,tagged,avail,col,certificate=True);assert alloc is not None
        I,d,cov=coverage(K,l,ext,tagged,avail,col);tagmap=dict(zip(tagged,col))
        # Direct coordinate-pencil specialization. Each covered coord has >=l DISTINCT labels.
        rng=np.random.default_rng(20261215+g);z={x:rng.integers(P,size=l,dtype=np.int64) for x in ext}
        P1=np.zeros((K,B),dtype=np.int64);P2=P1.copy();P1[:,:K]=np.eye(K,dtype=np.int64);P2[:,K:2*K]=np.eye(K,dtype=np.int64)
        e=np.eye(K,dtype=np.int64);rows=[];seen=[set() for _ in range(K)]
        for x in ext:
            p1,p2=np.zeros(K,dtype=np.int64),np.zeros(K,dtype=np.int64)
            a=alloc.get(x,[])
            if x in tagmap:
                p1=e[tagmap[x]]
                if a:p2=e[a[0]]
            else:
                if a:p1=e[a[0]]
                if len(a)>1:p2=e[a[1]]
            yy=np.zeros(B,dtype=np.int64);yy[:K]=p1;yy[K:2*K]=p2
            rows.extend([np.outer(P1@yy,z[x]).ravel(),np.outer(P2@yy,z[x]).ravel()])
            for k,v in enumerate(p1+p2):
                if v:seen[k].add(x)
        for j,k in tagmap.items():
            for x in avail[j]-{j}:rows.append(np.outer(e[k],z[x]).ravel());seen[k].add(x)
        assert all(len(v)>=l for v in seen)
        if rank(rows)!=K*l: # GF coincidence, not a mathematical obstruction
            return
        counts.append((g,K,l,len(ext),len(tagged),sum(d),K*l))
    return counts

def marker_order_verify(A,B,C,M,F,ass,order,seed):
    rng=np.random.default_rng(seed);s=len(M);K=[2*B-v for v in M];D=[v-B for v in M]
    Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];Qm=[y@(tt[:,None]*w)%P for y,tt,w in zip(Y,t,W)]
    marks=[tuple(g for g,n in sorted(a.items()) for _ in range(n)) for a in ass]
    rows=[[] for _ in M];cnt=0;tri=0
    for h in range(s):
        js=marks[h];j=len(js);fq=[Q[f] for f in sorted(F[h])]
        for i in range(M[h]):
            J=norm_one(Y[h],t[h],W[h],Qm[h],fq,i)
            if J is None:return
            if not j:continue
            H0=W[h]@J%P;E=H0[:j];r0,_,piv=rank_reduce(E)
            if r0!=j:return
            U=np.zeros((J.shape[1],j),dtype=np.int64);U[piv,:]=inv(E[:,piv]);w=H0@U%P
            assert np.array_equal(w[:j],np.eye(j,dtype=np.int64))
            for a,g in enumerate(js):
                if i<j and (i==a or order is None or order[js[i]]>=order[g]):continue
                for gg in set(js):
                    coeff=np.zeros(M[h],dtype=np.int64)
                    for k in range(M[h]):
                        if k==i:continue
                        coeff[k]=(int(k<j and js[k]==gg)-int(i<j and js[i]==gg))*pow(int(t[h][k]-t[h][i])%P,-1,P)%P
                    v=Q[gg][0]@(Y[h]@(coeff*w[:,a]%P)%P)%P
                    if gg==g:
                        exp=Q[g][0]@Y[h][:,a]*pow(int(t[h][a]-t[h][i])%P,-1,P)%P
                        assert np.array_equal(v,exp);rows[g].append((v,Z[h][i]))
                    elif i>=j or gg!=js[i]:assert not v.any()
                    else:assert order[gg]<order[g];tri+=1
                    cnt+=1
    ranks=[]
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]];S=kernel(np.concatenate([Z[g]]+[Z[h] for h in fs],axis=0));l=S.shape[1]
        if not l:continue
        rr=[np.outer(v,z@S%P).ravel()%P for v,z in rows[g]]
        for h in range(s):
            if h==g or h in fs:continue
            for i in range(M[h]):
                rr.extend(np.outer(pp@Y[h][:,i]%P,Z[h][i]@S%P).ravel()%P for pp in Q[g])
        r=rank(rr)
        if r!=K[g]*l:return
        ranks.append((g,r,K[g]*l))
    own=[]
    for h in range(s):
        for i in range(M[h]):
            x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,t[h][i]]
            for g in F[h]:x[2*g]=17*t[h][i]**2%P
            if i<len(marks[h]):x[2*marks[h][i]]=17*23%P
            own.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,cnt,tri,{'shape':[A,B,C],'owners':own}

def main():
    total=0;retry=0;minors=0
    rng=np.random.default_rng(20261215)
    for B in (5,6,7,8,9,11,13,16):
        for _ in range(12):
            H=int(rng.integers(2,8));cfg=[(B+int(rng.integers(0,2)),0) for _ in range(H)]
            cfg=[(M,int(rng.integers(1,M+1))) for M,_ in cfg]
            rem=sum(n*(M-B+2)%B for M,n in cfg)
            if not rem:continue
            l=max(1,(rem+int(rng.integers(0,2))*B-1)//B)
            for z in range(20):
                v=square_pool(B,cfg,l,int(rng.integers(2**31)))
                if v:break
                retry+=1
            assert v,(B,cfg,l);total+=1;minors+=v[1]
    print('square-pencil no-rotation exact pooled ranks',total,'coordinate minors',minors,'GF retries',retry,flush=True)
    witnesses=[]
    for A,B,C in [(6,5,11),(8,5,13),(12,5,19),(16,5,25),(20,6,31),(24,5,37),(24,6,37),(16,7,26)]:
        if not star(A,B,C):continue
        for z in range(10):
            v=star_verify(A,B,C,20261215+z,A<=20)
            if v:break
        assert v,(A,B,C);rr,w=v
        print('square-star true local targets',A,B,C,star(A,B,C,True),rr,'retry',z,flush=True)
        if w:witnesses.append(w)
    cases=[
        (10,8,49,[12,13,12,12,12],[[1,2],[2,3],[3,4],[0,4],[0,1]],[{4:1},{0:1},{},{},{}]),
        (12,8,61,[12,12,13,13,13,12],[[1,2],[2,3],[3,4],[4,5],[0,5],[0,1]],[{5:1},{0:1,5:1},{0:1},{1:2},{},{}]),
        (14,8,67,[13,12,12,13,12,12,13],[[1,2],[2,3],[3,4],[4,5],[5,6],[0,6],[0,1]],[{5:1},{4:1},{5:1},{2:1},{1:1},{1:1,4:1},{2:1}]),
        (10,9,60,[14,14,15,14,14],[[1,2],[2,3],[3,4],[0,4],[0,1]],[{4:1},{0:2},{1:2},{},{3:1}])]
    for idx,c in enumerate(cases):
        counts=matching_check(*c);assert counts;print('coordinate matching specialization',c[:3],counts,flush=True)
        for z in range(15):
            v=marker_order_verify(*c,None,20261215+idx+100*z)
            if v:break
        assert v,c;rr,n,tri,w=v;print('actual normalized supported-marker ranks',c[:3],rr,'identities',n,'triangular',tri,'retry',z,flush=True)
        if idx<2:witnesses.append(w)
    Path(__file__).with_name('literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:verify(w)
    print('PASS',flush=True)
if __name__=='__main__':main()

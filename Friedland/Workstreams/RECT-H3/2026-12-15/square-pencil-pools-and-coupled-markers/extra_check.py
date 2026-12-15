from check import *
from gate import gate,target_data,coverage,matching
from random import Random

if __name__=='__main__':
    cases=[
     ((12,8,62,[13,12,12,12,13,13],[[1,2],[2,3],[3,4],[4,5],[0,5],[0,1]],[{3:1},{},{1:1},{2:1,1:1},{3:2,2:1},{2:1}]),[1,3,2,5,0,4]),
     ((16,8,80,[13,13,13,12,13,12,12,13],[[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[0,7],[0,1]],[{3:2,5:1},{6:1,5:1},{5:1,6:1},{6:1},{7:1},{3:1},{5:1,3:1},{5:1,6:1,3:1}]),[1,3,0,2,7,4,5,6])]
    witnesses=[]
    for c,o in cases:
        A,B,C,M,F,ass=c
        assert not gate(A,B,C,M,F,ass)
        r=gate(A,B,C,M,F,ass,order=o);assert r
        counts=matching_check(*c,o);assert counts;print('strict ordered matching',c[:3],counts,flush=True)
        for z in range(15):
            v=marker_order_verify(*c,o,20261215+z)
            if v:break
        assert v;curs,n,tri,w=v;assert tri>0
        print('actual ordered normalized ranks',c[:3],curs,'identities',n,'earlier-block terms',tri,'retry',z,flush=True)
        if not witnesses:witnesses.append(w)
    Path(__file__).with_name('literal_ordered.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:verify(w)
    # local factorization certificates with B=K (strictly below 2K).
    rng=np.random.default_rng(42);ct=0
    for K in range(3,13):
        for M in (K+1,K+3):
            for J in (1,2,3):
                B=K;H=K*J;l=J*(3*M-1)
                # Use Vandermonde z for >= l distinct labels; GF1009 has enough for these sizes.
                ids=np.arange(1,H*M+1);Z=np.zeros((H*M,l),dtype=np.int64);Z[:,0]=1
                for i in range(1,l):Z[:,i]=Z[:,i-1]*ids%P
                E=np.eye(K,dtype=np.int64);T=np.roll(E,1,axis=0)
                pair=[];counts=[set() for _ in range(K)]
                for h in range(H):
                    k=h%K
                    for i in range(M):
                        p=E[k if i==0 else (k+1)%K];q=T@p
                        pair.append(np.concatenate((p,q)));idx=h*M+i
                        counts[k].add(idx);counts[int(np.argmax(p))].add(idx);counts[int(np.argmax(q))].add(idx)
                assert rank(np.array(pair))==K
                assert all(len(c)==l and rank(Z[sorted(c)])==l for c in counts)
                ct+=1
    print('small-pencil cyclic factorization local rank',ct,'PASS',flush=True)
    # arithmetic line gate auto for all l>=2, Kprime>=2 with n>=l.
    ct=0;rn=Random(42)
    for _ in range(200000):
        kp=rn.randrange(2,200);u=rn.randrange(0,200);l=rn.randrange(2,1000);n=max(l,(kp*l+u+1)//2)+rn.randrange(0,3)
        z=min(u,kp-1);assert n-l>=z+(kp-1-z)//2;ct+=1
    print('marker automatic line gate arithmetic',ct,'PASS',flush=True)

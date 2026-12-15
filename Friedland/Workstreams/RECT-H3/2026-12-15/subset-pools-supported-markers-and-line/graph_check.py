from check import *
from improved import gates

def verify_graph(A,B,C,M,F,p,d,seed,emit=False):
    rng=np.random.default_rng(seed);s=len(M);R=sum(M);K=[2*B-v for v in M];D=[v-B for v in M];F=[set(f) for f in F]
    Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];W=[kernel(y) for y in Y];Qm=[y@(tt[:,None]*w)%P for y,tt,w in zip(Y,t,W)];V=[rng.integers(P,size=(z,2),dtype=np.int64) for z in M]
    J=[]
    for h in range(s):
        fq=[Q[f] for f in sorted(F[h])];jh=[norm_one(Y[h],t[h],W[h],Qm[h],fq,i) for i in range(M[h])]
        if any(v is None for v in jh):return
        J.append(jh)
    summary=[]
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]];ps=[h for h in range(s) if p[h]==g];l=C-M[g]-sum(M[h] for h in fs)
        if l<=0:continue
        a,dec=gates(R,M,K,C,g,F,p,d,1,True);old=gates(R,M,K,C,g,F,p,d,0);assert a==0
        main,lr,N,P0,ch=dec;assert len(main)<=1
        rr=[];offset=0;done=False
        for h,lam,n in ch:
            lam=min(l-offset,lam)
            if lam==0:
                if lr==0:continue
                n=0
            else:n=(K[g]*lam+min(d[h]+2,K[g])-1)//min(d[h]+2,K[g])
            for i in range(n):
                z=np.zeros(l,dtype=np.int64);z[offset:offset+lam]=rng.integers(P,size=lam)
                rr.extend(np.outer(v,z).ravel()%P for v in partial(Y[h],t[h],W[h],J[h][i],Q[g],V[h],i))
            offset+=lam
            if offset==l:done=True;break
            if lr:
                # use remaining labels as ordinary pairs in complementary block
                for i in range(n,M[h]):
                    z=np.zeros(l,dtype=np.int64);z[l-lr:]=rng.integers(P,size=lr)
                    rr.extend(np.outer(p0@Y[h][:,i]%P,z).ravel()%P for p0 in Q[g])
        if not done:
            assert offset==l-lr
            for h in range(s):
                if h==g or h in fs or h in ps and h not in main:continue
                for i in range(M[h]):
                    z=np.zeros(l,dtype=np.int64);z[offset:]=rng.integers(P,size=lr)
                    vs=partial(Y[h],t[h],W[h],J[h][i],Q[g],V[h],i) if h in main else [p0@Y[h][:,i]%P for p0 in Q[g]]
                    rr.extend(np.outer(v,z).ravel()%P for v in vs)
        r=rank(rr)
        if r!=K[g]*l:return
        summary.append((g,old,r,K[g]*l))
    owner=None
    if emit:
        Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M];O=[]
        for h in range(s):
            for i in range(M[h]):
                x=np.zeros(A,dtype=np.int64);x[2*h:2*h+2]=[1,t[h][i]]
                for g in F[h]:x[2*g]=17*t[h][i]**2%P
                if p[h] is not None:x[2*p[h]:2*p[h]+2]=17*23*V[h][i]%P
                O.append([x.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
        owner={'shape':[A,B,C],'owners':O}
    return summary,owner

if __name__=='__main__':
    cases=[(18,8,79,[12]*6+[13]*3,[[3],[2,5],[1,4],[0,5],[0,6,8],[2],[3,5,7],[2,4],[0,3]],[1,6,None,None,7,4,1,1,1],[2,0,0,0,0,2,0,1,1]),(18,11,79,[16]*5+[17]*4,[[1],[6],[0],[7],[2],[3],[0],[5],[4]],[3,4,8,4,1,8,3,2,1],[1,2,1,2,1,2,2,3,2]),(18,11,92,[17]*8+[18],[[5,7],[2,6],[3,4],[0,1],[2,7],[4],[0,7],[5,8],[1,6]],[6,7,6,2,6,3,8,2,3],[0,0,0,0,0,3,0,1,1])]
    witnesses=[]
    for i,c in enumerate(cases):
        for j in range(15):
            res=verify_graph(*c,20261215+i+100*j,emit=i==0)
            if res:break
        assert res,c;sm,w=res;assert any(v[1]>0 for v in sm);print('salvaged genuine target ranks',c[:3],sm,'retry',j,flush=True)
        if w:witnesses.append(w)
    Path(__file__).with_name('literal_salvage.json').write_text(json.dumps(witnesses,separators=(',',':')))
    for w in witnesses:verify(w)
    print('PASS',flush=True)

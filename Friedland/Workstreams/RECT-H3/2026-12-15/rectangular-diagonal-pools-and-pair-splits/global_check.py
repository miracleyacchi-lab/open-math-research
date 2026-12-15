from check import *
from family import star
def verify_star(A,B,C,seed,emit=True):
    R,m,q,j,H,delta,benefit=star(A,B,C);s=A//2;M=[m]*j+[m+1]*q;K=[2*B-v for v in M]
    p=[None]*s
    for g in range(j):
        for h in range(j+g*H,j+(g+1)*H):p[h]=g
    rng=np.random.default_rng(seed);Y=[rng.integers(P,size=(B,z),dtype=np.int64) for z in M];t=[np.arange(1,z+1) for z in M];Q=[quotient_from(y,tt) for y,tt in zip(Y,t)];Z=[rng.integers(P,size=(z,C),dtype=np.int64) for z in M];W=[kernel(y) for y in Y];V=[rng.integers(P,size=(z,2),dtype=np.int64) for z in M]
    ranks=[]
    for g in range(s):
        S=kernel(Z[g]);rr=[]
        for h in range(s):
            if h==g:continue
            for i in range(M[h]):
                vs=partial(Y[h],t[h],W[h],np.eye(M[h]-B,dtype=np.int64),Q[g],V[h],i) if p[h]==g else [pp@Y[h][:,i]%P for pp in Q[g]]
                rr.extend(np.outer(v,Z[h][i]@S%P).ravel()%P for v in vs)
        x=rank(rr)
        if x!=K[g]*S.shape[1]:return
        ranks.append(x)
    raw=[]
    if emit:
        for h in range(s):
            for i in range(M[h]):
                xx=np.zeros(A,dtype=np.int64);xx[2*h:2*h+2]=[1,t[h][i]]
                if p[h] is not None:xx[2*p[h]:2*p[h]+2]=17*V[h][i]%P
                raw.append([xx.tolist(),Y[h][:,i].tolist(),Z[h][i].tolist()])
    return ranks,{'shape':[A,B,C],'owners':raw} if emit else None

def old_fixed(A,B,C):
    v=star(A,B,C)
    if not v:return
    R,m,q,j,H,delta,benefit=v;K=2*B-m;M=m+1;d=min(M-B+2,K)
    maxchunk=max([K*l-2*((K*l+d-1)//d) for l in range(M*d//K+1)])
    return max(0,H-1)*maxchunk+(benefit if H else 0)>=delta

if __name__=='__main__':
    from collections import Counter
    co=Counter();best=[]
    for A in range(6,120,2):
        for B in range(5,40):
            for C in range(A+B-1,min((A-1)*(B-1),5*A)):
                v=star(A,B,C)
                if not v or v[1]<=B:continue
                co['rect_star']+=1
                if B>=2*(2*B-v[1]):continue
                co['small_middle']+=1
                if not old_fixed(A,B,C):
                    co['fixed_old_chunk_fail']+=1;best.append((A*B*C,A,B,C,v))
    print('rectangular star arithmetic',dict(co),'small strict examples',sorted(best)[:12],flush=True)
    own=[];cases=[(8,5,19),(18,6,38)]
    for _,A,B,C,v in sorted(best):
        if (A,B,C) not in cases and A*B*C<=12000 and len(cases)<5:cases.append((A,B,C))
    for A,B,C in cases:
        for z in range(15):
            v=verify_star(A,B,C,20261215+z,A*B*C<=12000)
            if v:break
        assert v,(A,B,C)
        print('true rectangular-star targets',A,B,C,star(A,B,C),'old fixed',old_fixed(A,B,C),'ranks',v[0],'retry',z,flush=True)
        if v[1]:own.append(v[1])
    Path(__file__).with_name('literal_star.json').write_text(json.dumps(own,separators=(',',':')))
    for w in own:verify(w)
    print('PASS',flush=True)

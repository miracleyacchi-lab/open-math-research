"""Multiple mixed-point extension: arithmetic certificate, selected edge
rank audit, and literal compressed actual-factor matrix at nonzero slopes.
"""
import numpy as np
from verify import rank_mod, invmod
from math import ceil

def cd(x,y):return -(-x//y)
def lengths(d,K):
    assert 1<=K and 2*K<=d
    s=d+1
    b0=max(s,cd(d*d-K,2*K));b1=max(s,cd(d*d-K*K,2*K));b2=max(s,cd((d-K)**2,2*K))
    return b0,b1,b2

def plan(d,K,m=None):
    s=d+1;b0,b1,b2=lengths(d,K)
    out=[(i,c,b0,'full') for i in range(s-1) for c in (0,1)]+[(s-1,0,b1,'projected'),(s-1,1,b2,'bottom')]
    w=sum(x[2] for x in out)
    if m is None:m=w+d
    assert m>=w+d and cd(s*d*d,m+d)==K
    i,c,b,t=out[-1];out[-1]=(i,c,b+m-d-w,t)
    return out,m

def selected_audit(d,K,p,seed):
    rng=np.random.default_rng(seed);s=d+1;n=d*d-K;blocks,m=plan(d,K)
    E=np.eye(d,dtype=np.int64)[:,:K]
    keep=[i*d+j for i in range(d) for j in range(d) if not (i==j and i<K)]
    total=0;retries=0
    for i,c,b,tag in blocks:
        sh=[j-i for j in range(s) if j!=i]
        rows=[(t,(t+sh[j])%b) for t in range(b) for j in range(K)]
        cols=[((h-sh[j])%b,h) for h in range(b) for j in range(K,2*K)]
        assert len(set(rows+cols))==2*K*b
        if tag=='full':ix=keep
        elif tag=='projected':ix=[x*d+y for x in range(d) for y in range(d) if x>=K or y>=K]
        else:ix=[x*d+y for x in range(K,d) for y in range(K,d)]
        for attempt in range(100):
            U=rng.integers(p,size=(b,d,d),dtype=np.int64);V=rng.integers(p,size=(b,d,d),dtype=np.int64)
            # Edge (t,t+sh[j]) has U[t,j], V[t,j].
            ok=True
            for t in range(b):
                C=invmod(V[t].T,p)
                if C is None or rank_mod((C@E%p)[:K],p)!=K:ok=False;break
            if not ok:continue
            for h in range(b):
                C=invmod(np.stack([U[(h-sh[j])%b,j] for j in range(d)],axis=1),p)
                if C is None or rank_mod((C@E%p)[K:2*K],p)!=K:ok=False;break
            if not ok:continue
            W=[]
            for t in range(b):
                for j in range(K):W.append(np.outer(U[t,j],V[t,j]).reshape(-1)[ix])
            for h in range(b):
                for j in range(K,2*K):
                    t=(h-sh[j])%b;W.append(np.outer(U[t,j],V[t,j]).reshape(-1)[ix])
            if rank_mod(np.stack(W),p)==len(ix):break
        else:raise AssertionError(('selected',d,K,i,c,p))
        total+=len(ix);retries+=attempt
    print('MULTI_SELECTED',p,d,K,'m',m,'blocks',len(blocks),'rank_sum',total,'retries',retries,flush=True)


def block(d,K,b,p,rng,used,keep):
    s=d+1;n=len(keep);E=np.eye(d,dtype=np.int64)[:,:K];lam=np.arange(3,3+K,dtype=np.int64)
    for attempt in range(100):
        U=rng.integers(p,size=(s,b,d),dtype=np.int64);V=rng.integers(p,size=(s,b,d),dtype=np.int64)
        du={};dv={};ok=True
        for i in range(s):
            js=[j for j in range(s) if j!=i]
            for t in range(b):
                Q=invmod(np.stack([V[j,t]-V[i,(t+j-i)%b] for j in js],axis=1),p)
                if Q is None:ok=False;break
                dv[i,t]=Q@E%p
                Q=invmod(np.stack([U[j,(t+i-j)%b]-U[i,(t+i-j)%b] for j in js],axis=1),p)
                if Q is None:ok=False;break
                du[i,t]=Q@E%p
            if not ok:break
        if ok:break
    else:raise AssertionError('basis')
    tau=[]
    for i in range(s):
        vals=np.array([x for x in range(p) if x not in used[i]],np.int64)
        z=rng.choice(vals,size=b,replace=False);tau.append(z);used[i].update(z.tolist())
    J=np.zeros((2*K*b,2*s*n),np.int64)
    def flat(u,v):return np.outer(u,v).reshape(-1)[keep]%p
    for i in range(s):
        js=[j for j in range(s) if j!=i];off=2*i*n;P=J[:,off:off+n];Q=J[:,off+n:off+2*n]
        for t in range(b):
            for l in range(K):
                z=flat(U[i,t],E[:,l]);y=flat(E[:,l],V[i,t]);c=(t+i)%b
                P[l*b+t]-=z;Q[l*b+t]-=int(lam[l])*z
                P[(K+l)*b+c]-=y;Q[(K+l)*b+c]-=int(lam[l])*y
            for l,j in enumerate(js):
                h=(t+j-i)%b;den=pow(int((tau[i][h]-tau[i][t])%p),-1,p)
                z=flat(U[j,t]-U[i,t],V[j,t]-V[i,h]);c=(h+i)%b
                v=(-dv[i,t][l]*den*(lam-tau[i][t]))%p
                w=(du[i,h][l]*den*(lam-tau[i][h]))%p
                ids=np.arange(K)*b+t;idx=(K+np.arange(K))*b+c
                P[ids]+=v[:,None]*z;Q[ids]+=((v*tau[i][h])%p)[:,None]*z
                P[idx]+=w[:,None]*z;Q[idx]+=((w*tau[i][t])%p)[:,None]*z
    return J%p,attempt

def actual(d,K,p,seed):
    rng=np.random.default_rng(seed);s=d+1;blocks,m=plan(d,K)
    keep=[i*d+j for i in range(d) for j in range(d) if not (i==j and i<K)];n=len(keep);idx={v:i for i,v in enumerate(keep)}
    A=np.zeros((2*K*(d-1),2*s*n),np.int64);row=0
    for l in range(K):
        for side in (0,1):
            for j in range(d):
                if j==l:continue
                v=j*d+l if side==0 else l*d+j
                for i in range(s):A[row,2*i*n+idx[v]]=1;A[row,(2*i+1)*n+idx[v]]=3+l
                row+=1
    assert rank_mod(A,p)==len(A)
    out=[A];used=[set() for _ in range(s)];retry=0
    for i,c,b,tag in blocks:
        J,t=block(d,K,b,p,rng,used,keep);out.append(J);retry+=t
    M=np.concatenate(out);rr=rank_mod(M,p);assert rr==2*s*n,(d,K,p,rr,M.shape)
    r=s*(m-d)+K;assert cd(s*m*m,m+d)==r
    print('MULTI_ACTUAL',p,d,K,'format',(2*s,m,m),'r',r,'shape',M.shape,'rank',rr,'basis_retries',retry,flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for d,K in ((8,2),(9,3),(10,2)):
            selected_audit(d,K,p,5917+d)
            actual(d,K,p,8117+d)
    print('ALL_MULTI_CHECKS',6,flush=True)

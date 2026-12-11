"""Compact exact formula-level replay. Full actual array checks and logs are in the executed chat archive."""
import numpy as np
from color_gate import balanced,params,gate
from check import rank
from collections import deque
def poly(roots,p):
    f=[1]
    for x in roots:
        q=[0]*(len(f)+1)
        for i,c in enumerate(f):q[i]=(q[i]-c*x)%p;q[i+1]=(q[i+1]+c)%p
        f=q
    return f
def prodval(roots,x,p):
    q=1
    for t in roots:q=q*(x-t)%p
    return q
def cardinal(roots,i,p):
    x=roots[i];rest=roots[:i]+roots[i+1:]
    return [v*pow(prodval(rest,x,p),-1,p)%p for v in poly(rest,p)]
def layout(d,h,H,j,J):
    aL,bL,aR,bR=3*d+5,3*d+2,3*d+4,3*d+1
    hs,ts=balanced(h,H),balanced(j,J);assert gate(d,h,H,j,J)
    r=aL*h+bL*H;assert r==aR*j+bR*J
    RH=[list(range(i*aR,(i+1)*aR)) for i in range(j)]
    RL=[list(range(j*aR+l*bR,j*aR+(l+1)*bR)) for l in range(J)]
    rg=[];pools=[];cursor=0
    for l,t in enumerate(ts):
        ids=list(range(cursor,cursor+t));cursor+=t;rg.append(ids)
        pools.append(deque(RL[l]+[v for g in ids for v in RH[g]]))
    LH=[[] for _ in range(h)];lg=[];mask=np.zeros((h,J),bool);recv=np.empty(h,dtype=int);cursor=0
    for g,hg in enumerate(hs):
        ids=list(range(cursor,cursor+hg));cursor+=hg;lg.append(ids);recv[ids]=g;ptr=0
        for l,t in enumerate(ts):
            z=max(0,hg-t)
            for i in range(z):
                src=ids[(ptr+i)%hg];assert not mask[src,l]
                LH[src].append(pools[l].popleft());mask[src,l]=True
            ptr+=z
    unused=deque(v for pool in pools for v in pool)
    for grp in LH:
        assert len(grp)<=aL
        while len(grp)<aL:grp.append(unused.popleft())
    LL=[[unused.popleft() for _ in range(bL)] for _ in range(H)]
    assert not unused and len(set(v for grp in LH+LL for v in grp))==r
    return r,LH,RH,RL,rg,lg,recv,mask,max(min(x,y) for x in hs for y in ts)
def coefficients(b,c,p):
    d,h,H,j,J=params(b,c);r,LH,RH,RL,rg,lg,recv,mask,S=layout(d,h,H,j,J)
    rng=np.random.default_rng(202612111100+1009*b+101*c)
    vals=rng.choice(np.arange(1,50000),size=r+S,replace=False).tolist()
    x,lam=vals[:r],vals[r:];om=rng.integers(1,50000,size=S,dtype=np.int64)%p
    ln=[[x[i] for i in g] for g in LH];rn=[[x[i] for i in g] for g in RH];rl=[[x[i] for i in g] for g in RL]
    M=np.zeros((S,H,h),np.int64);N=np.zeros((S,j,J),np.int64);Ed=np.zeros((r,J),np.int64)
    for s,z in enumerate(lam):
        for i,f in enumerate(ln):M[s,recv[i],i]=(-1)**(d+1)*z*pow(prodval(f,z,p),-1,p)%p
    for l in range(J):
        roots=rl[l];zz=roots[0];L=cardinal(roots,0,p)
        def C(L,z):return sum((-1)**a*pow(z,3*(d-a),p)*L[3*a] for a in range(d+1))%p
        for ii,i in enumerate(RL[l]):Ed[i,l]=x[i]*C(cardinal(roots,ii,p),x[i])%p
        for g in rg[l]:
            f=rn[g];Fz=prodval(f,zz,p)
            for ii,i in enumerate(RH[g]):
                z=x[i];den=(zz-z)*prodval(f[:ii]+f[ii+1:],z,p)%p
                Ed[i,l]=-z*Fz*pow(den,-1,p)*C(L,z)%p
            for s,z in enumerate(lam):N[s,g,l]=z*Fz*C(L,z)*pow((zz-z)*prodval(f,z,p)%p,-1,p)%p
    for i,grp in enumerate(LH):
        for l in np.flatnonzero(mask[i]):assert any(Ed[z,l] for z in grp)
    blocks=0
    for g,ls in enumerate(lg):
        for l,rs in enumerate(rg):
            active=[i for i in ls if not mask[i,l]];n=len(active)
            assert n<=len(rs) and n<=S
            if not n:continue
            mm=M[:,g,active];nn=N[:,rs[:n],l].T
            assert rank(mm[:n,:],p)==rank(nn[:,:n],p)==n
            assert rank((nn*om)@mm%p,p)==n
            blocks+=1
    print((b,c,r),p,'poles',S,'diag',int(mask.sum()),'blocks',blocks,flush=True)
if __name__=='__main__':
    dims=[(5,7),(6,9),(11,13),(14,17),(18,21),(23,32),(24,27),(34,37),(45,50),(61,66),(91,97),(156,180),(187,216),(233,269),(1943,2222),(2223,2542),(3518,4022)]
    for b,c in dims:
        for p in (1000003,1000033):coefficients(b,c,p)

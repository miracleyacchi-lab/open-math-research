"""Finite exact local minors, each on a coordinate-normalized own-mark chart.
The common parameter space is irreducible; every local nonzero minor gives
an open condition there. This does not claim one numerically tested common tuple.
"""
import numpy as np
import hashlib,sys,time
from verify import R,menus
from literal import rank

def schedule(a,m):
    r=R(a,m);L=2*m-2;v=m*m-r
    ns=[b*v//L for b in range(2,a,2)]+[r]
    ks=[ns[0]]+[ns[i]-ns[i-1] for i in range(1,len(ns))]
    ss=[b*v-N*L for b,N in zip(range(2,a,2),ns)]+[0]
    gs=[]
    for i,S in enumerate(ss[:-1]):
        g=next((menus(S,G) for G in range(2,min(ks[i+1],10)+1) if sum(menus(S,G))<=ks[i+1]),None)
        if g is None:return None
        gs.append(g)
    return ks,gs+[()]

def make(a,m,i,p,ks,gs):
    r=R(a,m);k=ks[i];u=m-k;prev=gs[i-1] if i else ();out=gs[i]
    assert 2<=k<m and sum(prev)<=k
    rng=np.random.default_rng(2026120919+a*100003+m*97+i)
    # actual own x=(1,t), with identical t exactly on each incoming group.
    ts=rng.choice(np.arange(1,997,dtype=np.int64),k-sum(prev)+len(prev),replace=False)
    slopes=np.repeat(ts,list(prev)+[1]*(k-sum(prev)))
    # own pairs are matching coordinate units. Represent all tensors satisfying their arms.
    rr=[];cc=[];vv=[]
    for x in range(m):
        for y in range(m):
            if x<k and y<k:
                if x==y or slopes[x]!=slopes[y]:continue
                t=int(slopes[x])
            elif x<k:t=int(slopes[x])
            elif y<k:t=int(slopes[y])
            else:
                rr.extend([x,x]);cc.extend([y,y]);vv.extend([(1,0),(0,1)]);continue
            rr.append(x);cc.append(y);vv.append((-t,1))
    assert len(rr)==2*u*u+2*k*u+sum(g*(g-1) for g in prev)
    rr=np.array(rr);cc=np.array(cc);vv=np.array(vv,dtype=np.int64).T
    # non-own radial pairs: outgoing labels may be any of them, use first sum(out)
    Y=rng.integers(1,997,(r-k,m),dtype=np.int64);Z=rng.integers(1,997,(r-k,m),dtype=np.int64)
    A=Y[:,rr]*Z[:,cc]%p
    M=[A*vv[0]%p,A*vv[1]%p]
    pos=0;ws=[]
    for g in out:
        w=rng.integers(1,997,2,dtype=np.int64);ws.append(w);coeff=w@vv%p
        for l in range(pos,pos+g):
            for j in range(pos,pos+g):
                if l!=j:M.append((Y[j,rr]*Z[l,cc]%p)*coeff%p)
        pos+=g
    assert pos<=r-k
    mat=np.vstack(M)%p
    sha=hashlib.sha256(b''.join(np.asarray(t,dtype='<i8').tobytes() for t in (slopes,Y,Z,ws))).hexdigest()
    return mat,sha

def run(a,m,p):
    sc=schedule(a,m)
    if sc is None:print('NO_SCHEDULE',a,m,flush=True);return False
    ks,gs=sc
    print('SCHEDULE',a,m,p,'r',R(a,m),'ks',ks,'groups',gs,flush=True)
    good=True
    for i in range(len(ks)):
        M,sha=make(a,m,i,p,ks,gs);rk=rank(M,p);good &= rk==M.shape[1]
        print('REDUCED',a,m,p,i,M.shape,rk,sha,flush=True)
    print('RESULT',a,m,p,'PASS' if good else 'FAIL',flush=True)
    return good
if __name__=='__main__':
    for s in sys.argv[1:]:
        a,m=map(int,s.split(','));run(a,m,1009)

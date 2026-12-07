import random
import numpy as np
from numba import njit

@njit
def inv(x,p):
    r=1;e=p-2
    while e:
        if e%2:r=r*x%p
        x=x*x%p;e//=2
    return r

@njit
def add(B,used,v,p):
    N=len(v)
    for i in range(N):
        a=v[i]
        if a==0:continue
        if used[i]:
            for k in range(i,N):v[k]=(v[k]-a*B[i,k])%p
        else:
            q=inv(a,p)
            for k in range(i,N):B[i,k]=v[k]*q%p
            used[i]=True
            return 1
    return 0

def trial(v,u,extra,p,seed):
    rng=random.Random(seed);b=v+2*u;c=b+extra;t=v+3*u;h=3+(v-3)%3 if v>=3 else 6; t0=h if v>=3 else 8; us=u if v>=3 else u-2; coreV=v if v>=3 else h; v0=h if v>=3 else 2
    N=3*b*c;D=N-t*(b+c+1);B=np.zeros((N,N),dtype=np.int64);used=np.zeros(N,dtype=np.bool_);rank=0
    A=np.eye(3,dtype=np.int64);Y=np.eye(b,dtype=np.int64);Z=np.eye(c,dtype=np.int64)
    def vec(d):return np.array([rng.randrange(p) for _ in range(d)],dtype=np.int64)
    def make(inds,I):return vec(len(inds))@I[list(inds)] if len(inds) else np.zeros(len(I),dtype=np.int64)
    def ins(x,y,z):
        nonlocal rank
        rank+=add(B,used,np.einsum('i,j,k->ijk',x,y,z).ravel()%p,p)
    def point(x,y,z):
        for a in A:ins(a,y,z)
        for w in Y:ins(x,w,z)
        for w in Z:ins(x,y,w)
    if v>=3:
        for i in range(v):point(vec(3),Y[i],Z[i])
    else:
        anc=list(range(h))
        for i in range(t0):point(vec(3),make(anc,Y),make(anc,Z))
    for i in range(us):
        pair=[coreV+2*i,coreV+2*i+1];anc=list(range(h))
        for _ in range(3):point(vec(3),(make(pair,Y)+make(anc,Y))%p,(make(pair,Z)+make(anc,Z))%p)
    if rank!=N-D:return ('base',rank,N-D)
    groups=[('A',list(range(h)))]+[('S',list(range(i,i+3))) for i in range(h,coreV,3)]
    groups += [('P',list(range(coreV+2*i,coreV+2*i+6))) for i in range(0,us-us%3,3)]
    R=list(range(coreV+2*(us-us%3),b))
    if R:groups.append(('R',R))
    q=0
    def tile(I,J,d):
        nonlocal q
        for _ in range((d+2)//3):
            y,z=make(I,Y),make(J,Z)
            for x in A:ins(x,y,z)
            q+=1
            if rank!=min(N,N-D+3*q):return False
        return True
    def marks(k,I):return t0 if k=='A' else (len(I) if k=='S' else len(I)*3//2)
    for i,(k,I) in enumerate(groups):
        for j,(l,J) in enumerate(groups):
            if k in ('P','R') and l in ('P','R'):continue
            if k=='A' and l in ('A','P','R') or l=='A' and k in ('P','R'):continue
            d=3*len(I)*len(J)-marks(k,I)*len(J)-marks(l,J)*len(I)
            if i==j:d-=marks(k,I)
            if not tile(I,J,d):return ('pure',k,l,i,j,rank,min(N,N-D+3*q))
    for k,I in groups:
        if k=='P':
            J=list(range(h))+I
            if not tile(J,J,3*(2*v0-3)):return ('anchor',rank,min(N,N-D+3*q))
    for col in range(b,c-extra%3,3):
        J=list(range(col,col+3))
        for k,I in groups:
            if not tile(I,J,3*(3*len(I)-marks(k,I))):return ('extra3',rank,min(N,N-D+3*q))
    e=extra%3;J=list(range(c-e,c))
    if e:
        for k,I in groups:
            if k in ('A','R'):continue
            if not tile(I,J,e*(3*len(I)-marks(k,I))):return ('extraE',rank,min(N,N-D+3*q))
    I=list(range(h))+R
    d=3*h*h-t0*(2*h+1)+(us%3)*(2*v0-3)+e*(3*h-t0+3*(us%3))
    if not tile(I,I+J,d):return ('joint',rank,min(N,N-D+3*q))
    assert rank==N and q==(D+2)//3,(rank,N,q,D)
    return None

if __name__=='__main__':
    cases=[(2,2,0),(2,3,1),(2,4,2),(2,5,0),(2,6,3),(2,8,4)]
    success=0
    for p in (1009,1013):
        for i,args in enumerate(cases):
            for retry in range(10):
                seed=20261208+1000*i+retry
                err=trial(*args,p,seed)
                if err is None:print('PASS',args,p,'seed',seed,'retry',retry,flush=True);success+=1;break
                print('RETRY',args,p,seed,err,flush=True)
            else:print('FAIL',args,p,err,flush=True)
    print('summary',success,len(cases)*2,flush=True)

"""Exact F_1009 replay of the local moving-plane construction.
Combines the local bounds.py and verify.py; standalone replay (NumPy).
Observed local runs: fixed (A,B,d,n), arms, conormal rank:
(4,4,2,3) 4 8/8; (5,9,3,8) 5 15/15; (6,16,4,15) 6 24/24;
(7,16,4,15) 19 73/73; (9,15,3,8) 69 205/205;
(9,24,4,23) 15 59/59; (10,24,4,23) 34 132/132;
(12,54,6,53) 30 178/178; (13,60,6,59) 23 137/137.
Moving: (11,51,7,51) 81 510/510; (12,51,7,51) 125 816/816;
(11,35,5,34) 59 259/259; (12,48,6,47) 83 448/448.
Separately executed full Jacobian tests: (5,15,10) 750/750,
(6,15,8) 720/720, (7,11,7) 539/539. Selected DP: 4745 total,
2779 old, 2823 new. Full local package contains original scripts/logs.
"""
import numpy as np
from functools import lru_cache
def cd(a,b):return (a+b-1)//b
def group(l,d,j):
    if j==1:return max(1,min(l,d))
    g=2 if d>=2*j and l>j else 1
    z=min(d//j,1+l//(j-1))
    if z>=3:g=max(g,z)
    return g
def joint_H(n,j,g,m,e,d):
    f,v=divmod(n,g);w=[j*g]*f+([j*v] if v else [])
    H0=len(w)
    for H in range(max(H0,cd(n*j+m*e,d)),H0+cd(m*e,d)+1):
        cap=sorted([d-x for x in w]+[d]*(H-H0),reverse=True)
        if sum(cap[:m])>=m*e:return H,w+[0]*(H-H0)
    raise AssertionError((n,j,g,m,e,d))
@lru_cache(100000)
def bound(A,B,d,n):
    assert 1<=n<=min(B,A*d) and d>=2
    q=A*d-n;p=max(0,q-A-d+2);m=B-n;k,e=divmod(q,d)
    packed=k and e and A-k-d+1>=e
    U=cd(m*q,d) if packed else m*cd(q,d)
    if not p:return U,U,None
    h=(p-1)//(d-1);j=p-h*(d-1);l=A-h-1;g=group(l,d,j)
    def C(s):return cd(s*n*(d-1),d) if n>=d else s*n
    old=U+min(C(h+1),C(h)+cd(n,g));new=old;detail=None
    if packed and m:
        H,w=joint_H(n,j,g,m,e,d)
        t=m*k+C(h)+H
        if t<old:new=t;detail=(h,j,g,k,e,H,w)
    return old,new,detail
def moving_marked(A,B,d,n):
    q=A*d-n;p=max(0,q-A-d+2);m=B-n;k,e=divmod(q,d)
    if p<=0 or d<3:return None
    h,j=divmod(p,d-1)
    if not(h>=1 and 1<=j<d-1 and A-h-d+1>=j):return None
    def C(s):return cd(s*n*(d-1),d) if n>=d else s*n
    packed=k and e and A-k-d+1>=e
    U=cd(m*q,d) if packed else m*cd(q,d)
    t=C(h-1)+n+cd(n*j,d)+U
    if not e or not m or packed:t=min(t,C(h-1)+n+m*k+cd(n*j+m*e,d))
    return t
P=1009
rng=np.random.default_rng(20261215)
def random(*s):return rng.integers(0,P,s,dtype=np.int64)
def echelon(M,reduce=False):
    M=np.array(M,dtype=np.int64)%P
    m,n=M.shape;r=0;piv=[]
    for j in range(n):
        if r==m:break
        ii=np.flatnonzero(M[r:,j])
        if not len(ii):continue
        k=r+int(ii[0]);M[[r,k]]=M[[k,r]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        if reduce:
            c=M[:,j].copy();c[r]=0
            M[:,j:]=(M[:,j:]-c[:,None]*M[r,j:])%P
        else:
            c=M[r+1:,j].copy();M[r+1:,j:]=(M[r+1:,j:]-c[:,None]*M[r,j:])%P
        piv.append(j);r+=1
    return M,piv
def rank(M):return len(echelon(M)[1])
def ker(M):
    M,piv=echelon(M,True);n=M.shape[1];free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    if free:
        K[np.arange(len(free)),free]=1
        K[:,piv]=-M[:len(piv),free].T%P
    return K
def evaluate(K,x):return (K.transpose(0,2,1)@x).T%P
def impose(K,xs):
    if len(xs)==0:return K
    L=np.concatenate([evaluate(K,x) for x in xs])
    return (ker(L)@K.reshape(len(K),-1)%P).reshape(-1,*K.shape[1:])
def make_marks(A,B,d,n,early,j,g,mode):
    q=A*d-n;p=max(0,q-A-d+2);m=B-n
    for attempt in range(20):
        X=random(n,A);Z=random(n,d);x0=random(A);XX=random(early,A)
        base=ker(np.einsum('ia,iz->iaz',X,Z).reshape(n,A*d))
        if len(base)!=q:continue
        U=base.reshape(-1,A,d)
        Vs=[];Rs=[];E=[]
        for i in range(n):
            L=np.concatenate([np.kron(X[i:i+1],np.eye(d,dtype=np.int64)),np.kron(np.eye(A,dtype=np.int64),Z[i:i+1])])
            V=(ker(L@base.T%P)@base%P).reshape(-1,A,d)
            if len(V)!=p:break
            R=impose(V,XX);wanted=p-early*(d-1)
            if len(R)!=wanted:break
            Ei=evaluate(R,x0)
            if rank(Ei)!=min(wanted,d-1):break
            Vs.append(V);Rs.append(R);E.append(Ei)
        if len(Vs)!=n:continue
        if mode=='fixed' and any(rank(np.concatenate(E[i:i+g],axis=1))!=min(g,n-i)*j for i in range(0,n,g)):continue
        if rank(evaluate(U,x0))!=d:continue
        return X,Z,x0,XX,U,Vs,Rs,E
    raise AssertionError('no good marks')
def tensor_block(code,E):return np.kron(code[:,None],E)%P
def check_direct(fixed,blocks,H,d):
    mats=fixed+blocks
    if not mats:return True
    M=np.concatenate(mats,axis=1);return rank(M)==M.shape[1]
def run(A,B,d,n,mode,join=True):
    q=A*d-n;p=max(0,q-A-d+2);m=B-n;k,e=divmod(q,d)
    old,new,detail=bound(A,B,d,n)
    if mode=='fixed':
        assert detail is not None;early,j,g,k,e,H,w=detail;move_mark=False
    else:
        h,j=divmod(p,d-1);early=h-1;g=1;move_mark=True
        assert moving_marked(A,B,d,n) is not None
        if not join:assert e==0 or m==0
        H=cd(n*j+m*e,d);w=[]
    X,Z,x0,XX,U,Vs,Rs,E=make_marks(A,B,d,n,early,j,g,mode)
    fixed=[];items=[];arms=[]
    if not move_mark:
        for b,i in enumerate(range(0,n,g)):
            code=np.eye(H,dtype=np.int64)[:,b]
            for a in range(i,min(i+g,n)):fixed.append(tensor_block(code,E[a]))
    else:
        for i in range(n):items.append((i,Rs[i],1,j,ker(Z[i:i+1])))
    if e:
        for i in range(n,B):items.append((i,U,k,e,np.eye(d,dtype=np.int64)))
    for _ in range(30):
        codes=[random(H) for _ in items]
        blocks=[tensor_block(v,(random(s,len(Y))@Y%P).T) for v,(i,K,steps,s,Y) in zip(codes,items)]
        if check_direct(fixed,blocks,H,d):break
    else:raise AssertionError('ideal direct sum failed')
    individual={}
    for a,(i,K,steps,s,Y) in enumerate(items):
        for _ in range(30):
            xs=random(steps,A);R=impose(K,xs)
            if len(R)!=s:continue
            blk=tensor_block(codes[a],evaluate(R,x0));oldblock=blocks[a];blocks[a]=blk
            if check_direct(fixed,blocks,H,d):individual[i]=xs;break
            blocks[a]=oldblock
        else:raise AssertionError(('replacement',i))
    if not e:
        for i in range(n,B):
            for _ in range(20):
                xs=random(k,A)
                if len(impose(U,xs))==0:individual[i]=xs;break
            else:raise AssertionError('unmarked full rounds')
    C=cd(early*n*(d-1),d) if n>=d else early*n
    if C:
        goal=early*n*(d-1)
        for _ in range(20):
            candidates=[(random(early)@XX%P,random(n)) for b in range(C)]
            M=np.concatenate([np.concatenate([evaluate(V,x)*y[i]%P for i,V in enumerate(Vs)],axis=1) for x,y in candidates])
            if rank(M)==goal:break
        else:raise AssertionError('early compression')
        for x,y in candidates:arms.append((x,np.pad(y,(0,m))))
    for i,xs in individual.items():
        for x in xs:
            y=np.zeros(B,dtype=np.int64);y[i]=1;arms.append((x,y))
    for b in range(H):
        y=np.zeros(B,dtype=np.int64)
        if not move_mark and b<cd(n,g):y[b*g:min((b+1)*g,n)]=1
        for code,(i,K,steps,s,Y) in zip(codes,items):y[i]=code[b]
        arms.append((x0,y))
    cols=Vs+[U]*m
    M=np.concatenate([np.concatenate([evaluate(K,x)*y[i]%P for i,K in enumerate(cols)],axis=1) for x,y in arms])
    target=n*p+m*q;got=rank(M)
    assert got==target and len(arms)==C+(n if move_mark else 0)+m*k+H
    print(f'{mode} {(A,B,d,n)} t={len(arms)} old={old} rank={got}/{target} full_J={A*B*d}, replacements={len(items)}, H={H}',flush=True)
if __name__=='__main__':
    for case in [(4,4,2,3),(5,9,3,8),(6,16,4,15),(7,16,4,15),(8,18,4,15),(9,15,3,8),(9,24,4,23),(10,24,4,23),(12,54,6,53),(13,60,6,59)]:
        if bound(*case)[2] is not None:run(*case,'fixed')
    for case in [(11,51,7,51),(12,51,7,51),(11,35,5,34),(12,48,6,47)]:
        A,B,d,n=case;k,e=divmod(A*d-n,d)
        if B==n or e==0 or A-k-d+1>=e:run(*case,'moving')

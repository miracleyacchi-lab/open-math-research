"""Exact actual-factor boundary pivot construction, b=t+1, over two primes."""
import numpy as np
from collections import Counter


def rank(A,p):
    M=np.array(A,dtype=np.int64,copy=True)%p
    k=0
    for j in range(M.shape[1]):
        z=np.flatnonzero(M[k:,j])
        if not len(z): continue
        i=k+int(z[0]); M[[i,k]]=M[[k,i]]
        M[k]=M[k]*pow(int(M[k,j]),-1,p)%p
        v=M[:,j].copy();v[k]=0
        M=(M-v[:,None]*M[k])%p;k+=1
        if k==M.shape[0]: break
    return k


def pair_cells(cells):
    cells=list(cells);out=[]
    while cells:
        counts=Counter(c[2] for c in cells)
        assert len(cells)%2==0 and max(counts.values())<=len(cells)//2
        u,v=sorted(counts,key=lambda j:(-counts[j],j))[:2]
        x=next(c for c in cells if c[2]==u);cells.remove(x)
        y=next(c for c in cells if c[2]==v);cells.remove(y)
        out.append((x,y))
    return out


def witness(t,m,slopes,p,check_prefix=False):
    a,b=t+m,t+1;h=len(slopes);j0=slopes[0]
    assert 1<=h<=min(m,t-2)
    X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    A,B=np.eye(a,dtype=np.int64),np.eye(b,dtype=np.int64)
    P=np.eye(2,dtype=np.int64)
    rows=[]
    def add(x,y,z):rows.append(np.einsum('i,j,k->ijk',x,y,z).ravel())
    def radial(y,z):
        for x in P:add(x,y,z)
    for j in range(t):
        radial(A[j],B[j])
        for y in A:add(X[j],y,B[j])
        for z in B:add(X[j],A[j],z)
    removed=[]
    for l,j in enumerate(slopes):
        z=B[t].copy()
        if l:
            c=next(c for c in range(t) if c not in removed and c not in (j0,j))
            removed.append(c);z+=B[c]
        radial(A[t+l],z)
        for y in A:add(X[j],y,z)
    J=[j for j in range(t) if j not in removed]
    eps=int(len(set(slopes))==1)
    N=m*(t-h+1)+(m-h)+eps
    base=2*a*b-N
    assert rank(rows,p)==base,(t,m,slopes,p,'initial')
    # Pair the remaining independent scalar cells, avoiding eliminated columns.
    left=[];probes=[];colors=[j for j in J if j!=j0][:2]
    assert len(colors)==2
    for i in range(t,a):
        cells=[(i,j,j) for j in J]+([(i,t,j0)] if i>=t+h else [])
        if len(cells)%2:
            c=colors[len(left)%2];x=(i,c,c);cells.remove(x);left.append(x)
        probes+=pair_cells(cells)
    while len(left)>=2:probes.append((left.pop(0),left.pop(0)))
    special=(j0,t,j0) if eps else None
    if left and special:probes.append((left.pop(),special));special=None
    if left:probes.append((left.pop(),))
    if special:probes.append((special,))
    assert len(probes)==(N+1)//2
    for i,cs in enumerate(probes):
        y=sum((A[j] for j in sorted({c[0] for c in cs})),np.zeros(a,np.int64))
        z=sum((B[j] for j in sorted({c[1] for c in cs})),np.zeros(b,np.int64))
        radial(y,z)
        if check_prefix:assert rank(rows,p)==base+min(2*(i+1),N),(t,m,slopes,p,'prefix',i)
    assert rank(rows,p)==2*a*b,(t,m,slopes,p,'final')
    return len(probes)

if __name__=='__main__':
    n=0;prefix=0
    for t in range(3,8):
        for m in range(1,5):
            for h in range(1,min(m,t-2)+1):
                patterns={tuple([0]*h),tuple(i%2 for i in range(h)),tuple(i%t for i in range(h)),tuple((i*i+1)%t for i in range(h))}
                for slopes in sorted(patterns):
                    for p in (1009,1013):
                        pc=t<=5 and m<=3
                        z=witness(t,m,slopes,p,pc);n+=1
                        if pc:prefix+=z
    print('boundary witnesses',n,'all pass; intermediate prefix checks',prefix,flush=True)

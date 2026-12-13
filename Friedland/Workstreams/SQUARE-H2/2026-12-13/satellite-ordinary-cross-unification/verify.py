#!/usr/bin/env python3
"""Exact replay of all 22 explicit ordinary-cross witnesses."""
import numpy as np
P=1009

def unit(n,i):
    a=np.zeros(n,dtype=np.int64);a[i]=1;return a
def arr(v):return np.array(v,dtype=np.int64)
def rank(rows,N):
    M=np.array(rows,dtype=np.int64).reshape(-1,N)%P
    r=0
    for j in range(N):
        ids=np.flatnonzero(M[r:,j])
        if not len(ids):continue
        k=r+int(ids[0]);M[[r,k]]=M[[k,r]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        if r+1<len(M):M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j,None]*M[r,j:])%P
        r+=1
        if r==len(M):break
    return r
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()%P
def pair_marks(j):
    b=2*j
    return [(unit(3,i),unit(b,2*t)+i*unit(b,2*t+1)) for t in range(j) for i in range(3)]
def single_marks(xs):return [(arr(x),unit(len(xs),i)) for i,x in enumerate(xs)]
def singleton_unmarked(h,e):
    if h==3:
        rm=single_marks(np.eye(3,dtype=np.int64))
        probes=[(arr(y),unit(e,j)) for j in range(e) for y in [(1,1,1),(1,2,3)]]
        return rm,[],probes
    assert e==3
    if h==4:
        rm=single_marks([(1,0,0),(0,1,0),(0,0,1),(1,1,1)])
        pairs=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
        probes=[(unit(4,i)+unit(4,k),unit(3,j)) for j,ps in enumerate(pairs) for i,k in ps]
        probes += [(arr([2,1,1,2]),arr([1,2,0])),(arr([1,1,2,0]),arr([1,1,2]))]
        return rm,[],probes
    assert h==5
    rm=single_marks([(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3)])
    probes=[]
    for j,(i,k) in enumerate([(0,1),(0,2),(1,2)]):
        rest=[u for u in range(5) if u not in (i,k)]
        probes.append((unit(5,i)+unit(5,k),unit(3,j)))
        probes.append((sum((unit(5,u) for u in rest)),unit(3,j)))
        probes.append((sum(((v+1)*unit(5,u) for v,u in enumerate(rest))),unit(3,j)))
    probes.append((arr([1,2,3,0,0]),arr([1,1,1])))
    return rm,[],probes
def pair_unmarked(j,e):
    return pair_marks(j),[],[(unit(2*j,2*t+1),unit(e,l)) for t in range(j) for l in range(e)]
def pair_single(j):
    return pair_marks(j),single_marks([(t*t,t,1) for t in (1,2,3)]),[(unit(2*j,2*t+1),arr([1,1,1])) for t in range(j)]
def pair_pair():
    rm=pair_marks(1)
    cm=[(unit(3,i)+unit(3,(i+1)%3),arr([1,i])) for i in range(3)]
    return rm,cm,[]
def single_single(h,delta):
    rm=single_marks([(1,s,s*s) for s in range(1,h+1)])
    cm=single_marks(np.eye(3,dtype=np.int64))
    probes=[(unit(h,i)+delta*unit(h,(i+1)%h),arr([1,(i+1)**2,(i+1)**4])) for i in range(h)]
    return rm,cm,probes
def general_six():
    rm=[(arr([1,-1,0]),unit(6,0)),(arr([0,1,-1]),unit(6,1))]
    rm += [(unit(3,i),unit(6,2*t)+i*unit(6,2*t+1)) for t in (1,2) for i in range(3)]
    probes=[]
    for j,t in enumerate((3,4,5)):
        probes.append((unit(6,0)+unit(6,2)+t*unit(6,3),unit(3,j)))
        probes.append((unit(6,0)+unit(6,1),unit(3,j)))
    probes.append((unit(6,3),arr([1,1,1])))
    probes += [(unit(6,5),unit(3,j)) for j in range(3)]
    return rm,[],probes
def check(b,c,r,s,e,rm,cm,probes):
    assert len(rm)==r and len(cm)==s and len(probes)==e
    base=[tensor(x,y,unit(c,j)) for x,y in rm for j in range(c)]
    base += [tensor(x,unit(b,j),z) for x,z in cm for j in range(b)]
    N=3*b*c; R=r*c+s*b
    assert N-R==3*e and rank(base,N)==R
    rows=list(base)
    for i,(y,z) in enumerate(probes,1):
        rows += [tensor(unit(3,l),y,z) for l in range(3)]
        if rank(rows,N)!=R+3*i:return False
    return rank(rows,N)==N
def main():
    profiles=[(2,2,3,3,0,pair_pair())]
    profiles += [(2*j,3,3*j,3,j,pair_single(j)) for j in (1,2,3)]
    ds=[]
    for h in (3,4,5):
        for delta in range(1,20):
            w=single_single(h,delta)
            if check(h,3,h,3,h,*w):
                profiles.append((h,3,h,3,h,w));ds.append(delta);break
        else:raise AssertionError(('SxS',h))
    profiles += [(h,e,h,0,2*h*e//3,singleton_unmarked(h,e)) for h in (3,4,5) for e in (1,2,3) if e==3 or h==3]
    profiles += [(2*j,e,3*j,0,j*e,pair_unmarked(j,e)) for j in (1,2,3) for e in (1,2,3)]
    profiles += [(6,3,8,0,10,general_six())]
    assert len(profiles)==22
    for i,(b,c,r,s,e,w) in enumerate(profiles):
        assert check(b,c,r,s,e,*w),(i,b,c,r,s,e)
        print('PASS',i,(b,c,r,s,e),flush=True)
    print('SxS delta choices',ds,'ALL_OK',len(profiles),'profiles; prefixes',sum(x[4] for x in profiles))
if __name__=='__main__':main()

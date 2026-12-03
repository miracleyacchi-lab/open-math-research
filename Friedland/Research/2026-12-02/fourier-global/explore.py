import numpy as np, math, random

def rank(M,p=1009):
    M=np.array(M,dtype=np.int64).copy(); k=0
    for j in range(M.shape[1]):
        a=np.flatnonzero(M[k:,j]%p)
        if not len(a): continue
        i=k+a[0]; M[[k,i]]=M[[i,k]]; M[k]=M[k]*pow(int(M[k,j]),-1,p)%p
        M[k+1:] = (M[k+1:]-M[k+1:,j,None]*M[k])%p; k+=1
        if k==M.shape[0]: break
    return k

def blocks(A,B,C,r):
    b=[[] for _ in range(r)]
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            for k,z in enumerate(C): b[(x+y+z)%r].append((i,j,k))
    return b

def report(A,B,C,r,p=1009,fast=False):
    a,b,c=map(len,(A,B,C)); bs=blocks(A,B,C,r); ranks=[]; sizes=list(map(len,bs))
    for E in bs:
        M=np.zeros((a+b+c,len(E)),dtype=np.int64)
        for h,(i,j,k) in enumerate(E): M[i,h]=M[a+j,h]=M[a+b+k,h]=1
        ranks.append(rank(M,p))
        if fast and ranks[-1]<len(E): return None
    return sum(sizes)-sum(ranks),min(sizes),max(sizes),max(s-r for s,r in zip(sizes,ranks))

def beatty(c,r,phase=0): return [j for j in range(r) if ((j+1)*c+phase)//r>(j*c+phase)//r]

if __name__=='__main__':
  for a,b,c in [(3,3,4),(3,4,4),(4,4,4),(4,4,5),(4,5,6),(5,5,5),(5,6,7),(6,6,6),(7,7,7),(7,8,9),(8,8,8),(5,15,35),(6,18,49),(7,15,22),(8,30,44),(4,4,7)]:
    r=math.ceil(a*b*c/(a+b+c-2)); A=list(range(a)); B=[j*a%r for j in range(b)]; C=beatty(c,r)
    bal=report(A,B,C,r) if len(set(B))==b else 'dup'
    rng=random.Random(17); best=(10**6,); wit=None
    for t in range(250):
        AA=A if t%3==0 else rng.sample(range(r),a)
        BB=B if t%3==0 and len(set(B))==b else rng.sample(range(r),b)
        CC=beatty(c,r,rng.randrange(r)) if t%3==0 else rng.sample(range(r),c)
        bs=blocks(AA,BB,CC,r); lb=sum(max(0,len(E)-(a+b+c-2)) for E in bs)
        if lb>=best[0]: continue
        rep=report(AA,BB,CC,r)
        if rep[0]<best[0]: best=rep;wit=(AA,BB,CC)
        if best[0]==0:break
    print((a,b,c,r),'balanced',bal,'best',best,'witness',wit if best[0]==0 else None,flush=True)

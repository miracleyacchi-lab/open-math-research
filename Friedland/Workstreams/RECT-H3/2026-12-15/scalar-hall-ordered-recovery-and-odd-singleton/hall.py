from collections import Counter,deque
from itertools import combinations
from random import Random

def exact(K,l,N,groups,U):
    """groups[a] is source of marked coordinate a (<p), U[h] selected eval count."""
    p=len(groups);assert p<=K and K>=2 and l>=1
    assert all(0<=x<=l-1 for x in U.values())
    assert p+sum(U.values())<=N
    if l>N:return False
    d=[l-U[h]-1 for h in groups]+[l]*(K-p)
    base=2*N-p
    if sum(d)>base:return False
    def check(S):
        z=Counter(groups[a] for a in S if a<p)
        k=len(S)
        return sum(d[a] for a in S)<=base-sum(max(0,2-(k-num))*U[h] for h,num in z.items())
    if any(not check(S) for S in combinations(range(K),2)):return False
    for h in U:
        S=[a for a in range(p) if groups[a]==h]
        if len(S)>=3 and not check(S):return False
        if len(S)>=2:
            out=[a for a in range(K) if a not in S]
            if out and not check(S+[max(out,key=lambda a:d[a])]):return False
    return True

def exhaustive(K,l,N,groups,U):
    p=len(groups)
    if l>N:return False
    d=[l-U[h]-1 for h in groups]+[l]*(K-p)
    for k in range(2,K+1):
      for S in combinations(range(K),k):
        z=Counter(groups[a] for a in S if a<p)
        if sum(d[a] for a in S)>2*N-p-sum(max(0,2-k+num)*U[h] for h,num in z.items()):return False
    return True

class Flow:
    def __init__(self,n):self.G=[[] for i in range(n)]
    def add(self,a,b,c):
        u=[b,c,None];v=[a,0,u];u[2]=v;self.G[a].append(u);self.G[b].append(v);return u
    def max(self,s,t):
        val=0
        while True:
            lev=[-1]*len(self.G);lev[s]=0;Q=deque([s])
            while Q:
                a=Q.popleft()
                for b,c,_ in self.G[a]:
                    if c and lev[b]<0:lev[b]=lev[a]+1;Q.append(b)
            if lev[t]<0:return val
            itr=[0]*len(self.G)
            def dfs(a,f):
                if a==t:return f
                while itr[a]<len(self.G[a]):
                    e=self.G[a][itr[a]];b,c,v=e
                    if c and lev[b]==lev[a]+1:
                        x=dfs(b,min(f,c))
                        if x:e[1]-=x;v[1]+=x;return x
                    itr[a]+=1
                return 0
            while x:=dfs(s,10**18):val+=x

def layout(K,l,N,groups,U):
    p=len(groups);labels=[('marker',a) for a in range(p)]
    for h,u in U.items():labels.extend([('eval',h)]*u)
    labels.extend([('other',None)]*(N-len(labels)))
    d=[l-U[h]-1 for h in groups]+[l]*(K-p)
    S=K+N;T=S+1;f=Flow(T+1);arcs={}
    for a,z in enumerate(d):f.add(S,a,z)
    for i,(typ,h) in enumerate(labels):
        f.add(K+i,T,1 if typ=='marker' else 2)
        for a in range(K):
            if typ=='marker' and a==h:continue
            if typ=='eval' and a<p and groups[a]==h:continue
            arcs[a,i]=f.add(a,K+i,1)
    if f.max(S,T)!=sum(d):return
    pairs=[];sel=[]
    for i,(typ,h) in enumerate(labels):
        aa=([h] if typ=='marker' else [])+[a for a in range(K) if (a,i) in arcs and arcs[a,i][1]==0]
        assert len(aa)<=2 and len(aa)==len(set(aa))
        aa+=([0]*(2-len(aa)))
        pairs.append(tuple(aa))
        sel.append([a for a in range(p) if groups[a]==h] if typ=='eval' else [])
    return pairs,sel

def tests():
    rng=Random(4701);co=Counter()
    for _ in range(4000):
        K=rng.randrange(2,11);l=rng.randrange(1,15);N=l+rng.randrange(0,15);p=rng.randrange(K+1)
        if p>N:continue
        groups=[rng.randrange(1,max(2,p+1)) for a in range(p)]
        U={h:rng.randrange(l) for h in set(groups)}
        if p+sum(U.values())>N:continue
        e=exact(K,l,N,groups,U)
        assert e==exhaustive(K,l,N,groups,U)
        assert e==bool(layout(K,l,N,groups,U))
        if p<=K-2:
            scalar=K*l-2*N<=sum(U[h] for h in groups)
            assert e==scalar;co['scalar cases']+=1
        co['compressed equals all cuts and flow']+=1
    print('PASS',co,flush=True)

if __name__=='__main__':tests()

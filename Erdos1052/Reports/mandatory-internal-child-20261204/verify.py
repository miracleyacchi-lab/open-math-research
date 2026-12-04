import json, sys, numpy as np
from collections import defaultdict
from itertools import product
from math import gcd

B=int(sys.argv[1]) if len(sys.argv)>1 else 52
X=51; K=B-2; MOD=1<<B; N=1<<K
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
TRIAL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)

def rejected(p):
    if any(p!=d and p%d==0 for d in TRIAL): return True
    s=(p-1 & -(p-1)).bit_length()-1; d=(p-1)>>s
    for a in BASES:
        if a>=p: continue
        x=pow(a,d,p)
        if x!=1 and all(pow(x,1<<j,p)!=p-1 for j in range(s)):
            return True
    return False

def discrete_log(p):
    y=p if p%4==1 else -p
    # Determine the low exponent bits by removing a matching 5 power.
    r=y%MOD; result=0
    for bit in range(K):
        if r%(1<<(bit+3))!=1:
            result+=1<<bit
            r=r*pow(pow(5,1<<bit,MOD),-1,MOD)%MOD
    assert r==1 and pow(5,result,MOD)==y%MOD
    return result

def candidates():
    rows=[]; rejects=0
    for w in range(X+1):
        for h in range(1,B):
            p=(1<<h)*5**w-1
            if p<=5 or p%3!=1:continue
            if rejected(p): rejects+=1;continue
            l=discrete_log(p)
            rows.append((h,w,p,l))
    return rows,rejects

# Forward frontier, keeping minimum cost for each residual, not depth-first search.
# Pruning is via an independent suffix feasibility table of charge-indexed bitsets
# modulo 2^min(12,remaining bits).
def solve(rows):
    groups=[[] for _ in range(K)]
    for h,w,p,l in rows:
        if l:groups[(l&-l).bit_length()-1].append((l,w))
    opts=[]
    for i,g in enumerate(groups):
        by=[{},{}]
        for take in product((0,1),repeat=len(g)):
            cost=sum(w for bit,(_,w) in zip(take,g) if bit)
            if cost>X: continue
            v=sum(l>>i for bit,(l,_) in zip(take,g) if bit)%(1<<(K-i))
            by[v&1][v]=min(cost,by[v&1].get(v,X+1))
        opts.append([list(x.items()) for x in by])
    def suffix_min(i):
        b=min(12,K-i); size=1<<b; full=(1<<size)-1; v=[0]*(X+1);v[0]=1
        for j in range(i,i+b):
            for l,w in groups[j]:
                d=(l>>i)%size
                if not d:continue
                old=v.copy()
                for c in range(w,X+1):
                    a=old[c-w];v[c]|=((a<<d)|(a>>(size-d)))&full
        d=np.full(size, X+1, dtype=np.uint8)
        for c in range(X+1,-1,-1):
            if c>X:continue
            bits=v[c]
            while bits:
                low=bits&-bits;d[low.bit_length()-1]=c;bits-=low
        return d
    suffix=[suffix_min(i) for i in range(K+1)]
    target=(-discrete_log(3))%N
    states={(target-w)%N:w for w in range(X+1)}
    sizes=[]; transitions=0
    for i in range(K+1):
        mask=len(suffix[i])-1
        states={r:c for r,c in states.items() if c+int(suffix[i][r&mask])<=X}
        sizes.append(len(states))
        if not states:break
        if K-i<=12:
            exact=min(c+int(suffix[i][r]) for r,c in states.items())
            return {'survivors':len(states),'minimum':exact,'frontier_sizes':sizes,'transitions':transitions}
        ns={}; qmask=(1<<(K-i))-1
        for r,c in states.items():
            for l,w in opts[i][r&1]:
                transitions+=1
                if c+w>X:continue
                z=((r-l)&qmask)>>1
                if c+w<ns.get(z,X+1):ns[z]=c+w
        states=ns
    return {'survivors':len(states),'minimum':X+1,'frontier_sizes':sizes,'transitions':transitions}
if __name__=='__main__':
    rows,rej=candidates();result=solve(rows)
    print(json.dumps({'B':B,'XMAX':X,'candidate_count':len(rows),'composite_rejections':rej,'target':(-discrete_log(3))%N,**result},indent=2))


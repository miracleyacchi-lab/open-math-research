from joint import *
from itertools import product
def split():
    # assume 5 and 7 receive directly, a,e >=97
    L=loglo(1)
    R=F(693148,10**6)
    T=tail(64)+F(1,2**97)+F(1,3**97)
    bounds={(x,y):[] for x,y in product((0,1),repeat=2)}
    for i,j in [(1,0),(0,1),(1,1)]:
        s=[5,7,11,17,23,31,47,53]+[43]*i+[61]*j
        for mask in range(256):
            A=[[],[]]
            for k,p in enumerate(s[:8]):A[(mask>>k)&1].append(p)
            if i:A[mask>>2&1].append(43)
            if j:A[mask>>5&1].append(61)
            lo=[sum(map(loglo,t)) for t in A]
            hi=[sum(loghi(p)+(above(p,64) if p not in (5,7) and not(i and p==11) and not(j and p==31) else 0) for p in t)+T for t in A]
            l=max(lo[0],L-hi[1]);r=min(hi[0],R-lo[1])
            if l<=r:bounds[mask&1,mask>>1&1].append((int(l*10**6),int(r*10**6)+1))
    for key,pairs in bounds.items():
        ret=[]
        for l,r in sorted(pairs):
            if not ret or l>ret[-1][1]:ret.append([l,r])
            else:ret[-1][1]=max(r,ret[-1][1])
        print(key,ret)
split()

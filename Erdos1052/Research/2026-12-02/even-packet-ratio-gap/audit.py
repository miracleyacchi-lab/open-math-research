#!/usr/bin/env python3
"""Complete finite residue over-approximation; Python standard library only."""
from itertools import product
from math import prod, isqrt
from collections import Counter
import json

def compositions(total,n):
    if n==1:
        yield (total,); return
    for x in range(1,total-n+2):
        for ys in compositions(total-x,n-1): yield (x,)+ys

def enumerate_row(b,H):
    K=b+2; M=5**K; counts=Counter(); survivors=set(); known={}; pow5=[5**t%M for t in range(K+2)]
    for n in range(1,H+1):
        # Every forest admits a child-before-parent numbering; n is a root sentinel.
        for parents in product(*(range(i+1,n+1) for i in range(n))):
            roots=[i for i in range(n) if parents[i]==n]
            children=[[j for j in range(i) if parents[j]==i] for i in range(n)]
            for hs in compositions(H,n):
                if any(hs[i]!=1 for i in roots):continue
                counts['shapes']+=1
                ps=[];rs=[];r3=[];ts=[]; used=set()
                def dfs(i):
                    if i==n:
                        counts['complete']+=1
                        v=prod(rs[j] for j in roots)%M
                        if v not in (1+5**b,(1-5**b)%M):return
                        sign=1 if v==1+5**b else -1
                        def tree(j):return (hs[j],ts[j],tuple(sorted(tree(c) for c in children[j])))
                        f=tuple(sorted(tree(j) for j in roots))
                        survivors.add((sign,f));known[(sign,f)]=tuple(sorted(used));counts['surviving_numberings']+=1
                        return
                    h=hs[i];cs=children[i]
                    u=(2**h*prod(rs[j] for j in cs))%M
                    u3=(2**h*prod(r3[j] for j in cs))%3
                    exact=2**h*prod(ps[j] for j in cs) if all(ps[j] is not None for j in cs) else None
                    for t in range(K+2):
                        counts['trials']+=1
                        # t=K and K+1 represent all t>=K with respective parity.
                        p=exact*5**t-1 if exact is not None and t<K else None
                        z3=(u3*pow(5,t,3)-1)%3
                        if z3==0 and p!=3:continue
                        if p is not None:
                            if p<=1 or p==5 or p in used:continue
                            if any(p%q==0 for q in range(3,min(isqrt(p),100)+1,2)):continue
                            if i in roots:
                                v=p-1; odd=v//(v&-v);z=pow(5,odd,p)
                                if pow(z,b,p)==1 or pow(z,2*b,p)!=1:continue
                        ps.append(p);rs.append((u*pow5[t]-1)%M);r3.append(z3);ts.append(t)
                        if p is not None:used.add(p)
                        dfs(i+1)
                        if p is not None:used.remove(p)
                        ps.pop();rs.pop();r3.pop();ts.pop()
                dfs(0)
    rows=[{'sign':s,'forest':f,'known':known[s,f]} for s,f in sorted(survivors)]
    if H<=5:assert not rows
    if H==6:assert all(19 in r['known'] for r in rows if r['sign']==1)
    return {'b':b,'H':H,'counts':dict(counts),'canonical_survivors':rows}

if __name__=='__main__':
    print(json.dumps({'status':'SQUAREFREE_PACKET_RESIDUE_AUDIT_ACCEPTED','rows':[enumerate_row(b,H) for b in (2,4) for H in (5,6)]},sort_keys=True,indent=2))

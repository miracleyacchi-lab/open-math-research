"""Exact finite replay of the packing lemma and two literal donor plans."""
from functools import lru_cache
from itertools import combinations
from random import Random

def brute(M,B,rows):
    rows=tuple(sorted(rows,reverse=True))
    @lru_cache(None)
    def rec(i,loads):
        if i==len(rows): return True
        d,t=rows[i]
        for js in combinations([j for j,x in enumerate(loads) if x+d<=B],t):
            z=list(loads)
            for j in js: z[j]+=d
            if rec(i+1,tuple(sorted(z))): return True
        return False
    return rec(0,(0,)*M)

def chain(M,B,rows):
    loads=[0]*M
    for d,t in sorted(rows,reverse=True):
        if t>M: return False
        loads.sort()
        for i in range(t): loads[i]+=d
    return max(loads,default=0)<=B

def special(M,B,rows,d):
    # d=0 denotes no middle class: each heavy weight is > B/2.
    heavy=[(w,t) for w,t in rows if w>1 and w!=d]
    middle=[t for w,t in rows if w==d]
    unit=sorted((t for w,t in rows if w==1),reverse=True)
    assert all(2*w>B and (not d or w+d>B) for w,t in heavy)
    N=M-sum(t for w,t in heavy)
    if N<0 or any(t>N for t in middle): return False
    k,s=divmod(sum(middle),N) if N else (0,0)
    if d*(k+bool(s))>B: return False
    total=0
    for q,t in enumerate(unit,1):
        total+=t
        F=sum(u*min(q,B-w) for w,u in heavy)
        F+=(N-s)*min(q,B-d*k)+s*min(q,B-d*(k+1))
        if total>F: return False
    return True

def previous(M,B,rows):
    loads=[0]*M
    for d in range(B,0,-1):
        order=sorted(range(M),key=lambda i:loads[i]); p=0
        for w,t in rows:
            if w!=d: continue
            for j in range(t):
                loads[order[(p+j)%M]]+=d
            p+=t
    return max(loads,default=0)<=B

def verify(a,b,c,blocks):
    R=(a*b*c+a+b+c-3)//(a+b+c-2)
    E=a*b-R
    assert sum(B for B,cs,d in blocks)==b
    assert sum(e for B,cs,d in blocks for _,e in cs)==E
    for B,cs,d in blocks:
        assert sum(s for s,e in cs)==a
        assert all(0<=e<=min(s*B,B+max(0,s-2)) for s,e in cs)
        n=a*B-sum(e for s,e in cs); M=R-n
        rows=[]
        for s,e in cs:
            ni=s*B-e; v=n-ni
            for i in range(s):
                w=e//s+(i<e%s)
                if w: rows.append((w,max(0,c-ni-v//w)))
        assert special(M,B,rows,d)
        assert not previous(M,B,rows)
    print((a,b,c),"R",R,"E",E,"blocks",len(blocks),"PASS")

rng=Random(821)
for _ in range(5000):
    M=rng.randint(0,4); B=rng.randint(2,8)
    if rng.randrange(2):
        A=[1]+[d for d in (2,4,8) if d<=B]
        rows=[(rng.choice(A),rng.randint(0,M+1)) for j in range(rng.randint(0,5))]
        assert chain(M,B,rows)==brute(M,B,rows)
    else:
        d=rng.randint(2,B//2) if B>=4 and rng.randrange(2) else 0
        A=[1]+([d] if d else [])+list(range(B-d+1 if d else B//2+1,B+1))
        rows=[(rng.choice(A),rng.randint(0,M+1)) for j in range(rng.randint(0,5))]
        assert special(M,B,rows,d)==brute(M,B,rows)
print("PASS 5000 deterministic tiny packing comparisons")
verify(9,10,21,[(3,[(8,9),(1,3)],0)]*2+[(4,[(6,8),(2,4),(1,4)],2)])
verify(25,36,69,[(4,[(1,4)]*3+[(3,5)]*2+[(4,6)]*4,2)]*9)

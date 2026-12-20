from itertools import combinations
from math import prod
from collections import defaultdict

# Polynomial represented by mask -> coefficient; no shared variables between children.
def mul(P,Q):
    R=defaultdict(int)
    for i,x in P.items():
        for j,y in Q.items():
            assert not i&j
            R[i|j]+=x*y
    return {i:x for i,x in R.items() if x}

def audit(b,parents,w,C,selected,B=1):
    n=len(w); kids=[[] for _ in w]; roots=[]
    for i,p in enumerate(parents):
        (roots if p<0 else kids[p]).append(i)
    A=[]; polys=[]; masks=[]; upper=[]; c=3 if b==2 else 2
    for i in range(n):
        actual=C[i]*b**w[i]*prod(A[j] for j in kids[i])-1
        assert actual>=1
        A.append(actual)
        M=C[i]*(1 if i in selected else b**w[i]); mask=(1<<i) if i in selected else 0
        P={mask:M}; top=mask; U=M
        for j in kids[i]:
            P=mul(P,polys[j]); top|=masks[j]; U*=upper[j]
        P[0]=P.get(0,0)-1; P={k:v for k,v in P.items() if v}
        polys.append(P); masks.append(top); upper.append(U)
        L=P[top]; norm=sum(map(abs,P.values())); m=top.bit_count()
        assert L>0 and L<=U
        if m: assert norm<=c**m*L-1
        else: assert norm==L==actual
        assert sum(v*b**sum(w[j] for j in selected if k>>j&1) for k,v in P.items())==actual
    P={0:B}; top=0
    for j in roots: P=mul(P,polys[j]); top|=masks[j]
    L=P[top]; norm=sum(map(abs,P.values())); W=sum(w[i] for i in selected)
    G=B*prod(C); assert norm<=c**len(selected)*L
    assert L<=G*b**(sum(w)-W)
    val=B*prod(A[j] for j in roots)
    assert val==sum(v*b**sum(w[j] for j in selected if k>>j&1) for k,v in P.items())
    # When the leading coefficient is not a b-power, check the exact gap for any matched source.
    return A,L,norm,val

state=20261220
def rnd(n):
    global state
    state=(1664525*state+1013904223)&0xffffffff
    return state%n

num=0
for b in (2,3,5,11):
    for _ in range(400):
        r=1+rnd(8); parents=[]; w=[]; C=[]; sel=set()
        for i in range(r):
            parents.append(-1 if i==r-1 or rnd(3)==0 else i+1+rnd(r-i-1))
            w.append(1+rnd(7) if b==2 else rnd(7))
            C.append([1,3,5,7][rnd(4)] if b==2 else [2,4,8,16][rnd(4)])
            if w[-1]>0 and rnd(2)==0:sel.add(i)
        if not sel: sel={i for i in range(r) if w[i]>0}
        audit(b,parents,w,C,sel,1 if b==2 else 2); num+=1
print('synthetic polynomial forests',num)

# Exact known UPNs, components supplied explicitly, verify all arithmetic first.
fixtures=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},
 {2:6,3:1,5:1,7:1,13:1},
 {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]

def vp(x,b):
    k=0
    while x%b==0: x//=b;k+=1
    return k

source_count=subsets=0
for fs in fixtures:
    assert prod(p**e+1 for p,e in fs.items())==2*prod(p**e for p,e in fs.items())
    special={p for p,e in fs.items() if p==2 or e>=2}
    ordinary=sorted(set(fs)-special)
    supplier={}
    for p in ordinary:
        src=[q for q,e in fs.items() if (q**e+1)%p==0]
        assert len(src)==1; supplier[p]=src[0]
    def owner(p):
        while p not in special:p=supplier[p]
        return p
    for b in special:
        N=fs[b]; S=[p for p in ordinary if owner(p)==b]
        parents=[-1 if supplier[p]==b else S.index(supplier[p]) for p in S]
        w=[vp(p+1,b) for p in S]; C=[]
        for p,z in zip(S,w):
            C.append((p+1)//(b**z*prod(q for q in S if supplier[q]==p)))
        B=(b**N+1)//prod(p for p in S if supplier[p]==b)
        if sum(w)>N:continue
        source_count+=1
        positive=[i for i,x in enumerate(w) if x]
        c=3 if b==2 else 2
        for k in range(1,len(positive)+1):
            for U in combinations(positive,k):
                U=set(U); A,L,norm,val=audit(b,parents,w,C,U,B)
                assert A==S and val==b**N+1
                W=sum(w[i] for i in U); mn=min(w[i] for i in U)
                assert b**(W+mn)<=2*c**k*b**N
                if k==1:
                    i=next(iter(U)); assert 2*w[i]<=N+(2 if b==2 else 0)
                subsets+=1
print('exact known UPN source forests',source_count,'nonempty subsets',subsets)

# Independent primality test used only on small regression fixtures.
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    d=3
    while d*d<=n:
        if n%d==0:return False
        d+=2
    return True
root_pairs=0
for b in (3,5,7,11,13,17,19):
    for h in range(1,6):
        for w in range(1,6):
            p=2**h*b**w-1
            if not prime(p):continue
            for e in range(1,61):
                if pow(b,e,p)!=p-1:continue
                assert h==1 and pow(2,2*e,p)==1
                if b%3==2:assert w%2==0 and pow(2,e,p)==1
                k=(2*e+w)//(2*w); r=e-k*w
                assert 2*abs(r)<=w
                E=(2**k+b**r) if r>=0 else (1+2**k*b**(-r))
                assert E%p==0 and b**w<=2**(2*k+2)
                root_pairs+=1
print('mixed root-leaf congruence pairs',root_pairs)

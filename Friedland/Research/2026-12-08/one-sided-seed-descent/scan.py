from math import gcd,lcm
from itertools import permutations
from functools import lru_cache
from fractions import Fraction

def ceildiv(a,b):return -(-a//b)

def perfect_axis(x,y,z,r):
    # assume strict critical, exact rank budget
    assert x*y*z==r*(x+y+z-2) and z<r<(y-1)*z
    H=y*z-r
    L=lcm(z//gcd(r,z),(y+z-2)//gcd(x,y+z-2))
    # each local seed width must satisfy rank >= each local dimension
    W=max(2,ceildiv(y*z,r),ceildiv((y-2)*z,H-z))
    w=W+(z-W)%L
    k=1+L//gcd(L,z)
    if k*w>z:return None
    widths=[w]*(k-1)+[z-(k-1)*w]
    seeds=[]
    for v in widths:
        assert v<z and (r*v)%z==0 and (x*(y+v-2))%(y+z-2)==0
        s=r*v//z; a=x*(y+v-2)//(y+z-2)
        assert s>=max(a,y,v) and s*(a+y+v-2)==a*y*v
        assert (x-a)*(y*v-s)==v*(r-s)
        seeds.append((a,y,v,s))
    return seeds

def candidates(x,y,z,r,v):
    # exact allowed budget for this sufficient construction.  D=0 cases
    # also allowed, provided local full tangent is already known.
    B=x+y-2
    sigma=r*(B+z)-x*y*z
    L=max(v,ceildiv(v*(x*y-r),B))
    U=min((y-1)*v,r-1,(v*(x*y-r)+sigma)//B)
    for s in range(L,U+1):
        H=y*v-s
        if H<=0: continue
        a=min(x,s*(y+v-2)//H)
        D=x-a;k=r-s
        if a<2 or D*H>v*k or (D>0 and k<D):continue
        # Require smaller seed be in proven or conjectural regime,
        # with its r_i at least necessary rank for small or unbalanced formats.
        if s<local_required(a,y,v):continue
        yield (a,y,v,s)

def local_required(a,b,c):
    a,b,c=sorted((a,b,c))
    if a==1:return min(b,c)
    if a==2:return min(c,2*b)
    if c>(a-1)*(b-1):return min(c,a*b)
    return ceildiv(a*b*c,a+b+c-2)+(a==3 and b==c and b%2==1)

@lru_cache(None)
def known_base(a,b,c):
    # mathematical literature baseline: min axis <=4, cubes, or outside critical.
    # No unverified research result counted here.
    return a<=4 or a==b==c or c>(a-1)*(b-1)

@lru_cache(None)
def descent(a,b,c):
    r=local_required(a,b,c)
    if known_base(a,b,c):return True
    # full-rank conjecture for a<=4 and cubes known; for other dimensions recursively
    # seek witnesses via two/multiple pure blocks. No mixed point used.
    if a*b*c!=r*(a+b+c-2):return False
    for x,y,z in sorted(set(permutations((a,b,c)))):
        plan=perfect_axis(x,y,z,r)
        if plan and all(descent(*sorted((i,j,k))) for i,j,k,s in plan):return True
    return False

def verify():
    n=axes=0; positive=0; closed=0; bad=[]; examples=[]
    for a in range(3,46):
        for b in range(a,71):
            for c in range(b,min((a-1)*(b-1),120)+1):
                N=a*b*c; den=a+b+c-2
                if N%den:continue
                r=N//den;n+=1
                plans=[(xyz,perfect_axis(*xyz,r)) for xyz in sorted(set(permutations((a,b,c))))]
                axes+=len(plans)
                if any(p for _,p in plans):positive+=1
                elif len(bad)<8:bad.append((a,b,c,r))
                if not known_base(a,b,c) and descent(a,b,c):
                    closed+=1
                    if len(examples)<12:examples.append((a,b,c,r,next((xyz,p) for xyz,p in plans if p and all(descent(*sorted((i,j,k))) for i,j,k,s in p))))
    print('perfect formats',n,'axis tests',axes,'arithmetically reducible',positive,'recursive closures from literature base',closed)
    print('irreducible examples',bad)
    print('example closures',examples)
    # Independent small brute-force count of partitions in the precise perfect model.
    count=0
    for x in range(3,16):
      for y in range(3,16):
       for z in range(3,26):
        if any(v>(u-1)*(w-1) for v,u,w in [(x,y,z),(y,x,z),(z,x,y)]):continue
        if x*y*z%(x+y+z-2):continue
        r=x*y*z//(x+y+z-2)
        allowed=[]
        for v in range(1,z):
            if r*v%z or x*(y+v-2)%(y+z-2):continue
            a=x*(y+v-2)//(y+z-2);s=r*v//z
            if min(a,y,v)>=2 and s>=max(a,y,v):allowed.append(v)
        dp=[True]+[False]*z
        for j in range(1,z+1):dp[j]=any(v<=j and dp[j-v] for v in allowed)
        assert dp[z]==(perfect_axis(x,y,z,r) is not None),(x,y,z,r,allowed)
        count+=1
    print('independent perfect partition DP',count,'PASS')

if __name__=='__main__':verify()

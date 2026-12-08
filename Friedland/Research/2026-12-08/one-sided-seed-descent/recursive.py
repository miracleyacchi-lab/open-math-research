from math import gcd,lcm
from functools import lru_cache
from itertools import permutations
from scan import ceildiv,local_required,known_base,perfect_axis

def min_seed(x,y,v,r,s):
    k=r-s
    H=y*v-s
    if H<=0:d=x-1
    elif s<v:d=k//y
    else:d=min(k,v*k//H)
    return max(1,x-d)

@lru_cache(None)
def solve(a,b,c):
    if known_base(a,b,c):return ('base',)
    r=local_required(a,b,c)
    for x,y,z in sorted(set(permutations((a,b,c)))):
        B=x+y-2; sigma=r*(B+z)-x*y*z
        options=[]
        for v in range(1,z):
            lo=max(1,ceildiv(v*(x*y-r),B)); hi=min(r-1,(v*(x*y-r)+sigma)//B)
            for s in range(lo,hi+1):
                p=min_seed(x,y,v,r,s)
                if s<local_required(p,y,v):continue
                if solve(*sorted((p,y,v))):options.append((p,y,v,s))
        # Width and point-count exact; bitsets with explicit traceback for any solution.
        bits=[0]*(z+1);bits[0]=1; mask=(1<<(r+1))-1
        for j in range(1,z+1):
            w=0
            for p,y0,v,s in options:
                if v<=j:w|=bits[j-v]<<s
            bits[j]=w&mask
        if (bits[z]>>r)&1:
            j=z;t=r;plan=[]
            while j:
                p,y0,v,s=next(o for o in options if o[2]<=j and o[3]<=t and ((bits[j-o[2]]>>(t-o[3]))&1))
                plan.append((p,y0,v,s));j-=v;t-=s
            assert t==0
            return ((x,y,z),tuple(plan))
    return None

def verify_two_arm():
    # Compare Dmax to complete exact two-arm theorem on all small dimensions.
    count=0
    for x in range(1,10):
      for y in range(2,8):
       for v in range(1,9):
        for s in range(1,y*v+3):
         for k in range(16):
          p=min_seed(x,y,v,s+k,s)
          best=0
          for D in range(x):
            if D==0:rank=0
            else:
              P=min(s,y*v);Q=min(k,y*D)
              if P<v:rank=v*Q+P*min(D,y*D-Q)
              elif Q<D:rank=D*P+Q*min(v,y*v-P)
              else:rank=min(y*D*v,D*P+v*Q)
            if rank==y*D*v:best=D
          assert x-p==best,(x,y,v,s,k,p,best)
          count+=1
    print('full two-arm formula comparisons',count,'PASS')

def main():
    verify_two_arm()
    count=nonperfect=perfect=fail=0;examples=[];varied=[]
    for a in range(5,13):
      for b in range(a,21):
       for c in range(b,min((a-1)*(b-1),35)+1):
        if a==b==c:continue
        count+=1;r=local_required(a,b,c)
        out=solve(a,b,c)
        if not out:fail+=1;continue
        if a*b*c==r*(a+b+c-2):perfect+=1
        else:
          nonperfect+=1
          xyz,plan=out
          if len(examples)<8:examples.append((a,b,c,r,xyz,plan))
          if any(i[3]*j[2]!=j[3]*i[2] for i in plan for j in plan) and len(varied)<8:
            varied.append((a,b,c,r,xyz,plan))
    print('formats',count,'perfect closures',perfect,'nonperfect closures',nonperfect,'not closed in this recursion',fail)
    print('nonperfect examples',examples)
    print('unequal density examples',varied)
    print('memo',solve.cache_info())
if __name__=='__main__':main()

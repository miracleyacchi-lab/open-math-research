from fractions import Fraction
from math import gcd,lcm
from collections import Counter

def neighbors(u,S,d):
    D=S+d
    if D%d==0:return (1,D//d),(1,D//d)
    if D>u*d:
        p=D//d;return (1,p+1),(1,p)
    lo=(0,1);hi=(1,1)
    for l in range(1,u+1):
        k=d*l//D
        if k*D==d*l:
            g=gcd(k,l);return (k//g,l//g),(k//g,l//g)
        if k*lo[1]>lo[0]*l:lo=(k,l)
        if (k+1)*hi[1]<hi[0]*l:hi=(k+1,l)
    assert lo[0]>0 and hi[0]*lo[1]-lo[0]*hi[1]==1
    return lo,hi

def bound(r,t,S,d,lo,hi):
    p,q=lo;P,Q=hi
    if t*Q>=P*r:return 0
    x=P*r-Q*t;y=q*t-p*r
    assert x>=0 and y>=0 and x*q+y*Q==r and x*p+y*P==t
    return x*(q*d-p*(S+d))

def run(umax=24,vmax=110):
    C=Counter();samples=[];improved=[];best=None
    for u in range(4,umax+1):
      for v in range(u,vmax+1):
       S=u+v-2
       for d in range(2,S-1):
        r=u*v-S-d;D=S+d;lo,hi=neighbors(u,S,d)
        low=max(1,(r*d+D-1)//D);high=min((r+S+r*d-1)//(D+1),(r-1)//2,r-v)
        for t in range(low,high+1):
         n=r-t
         if n>(u-1)*(v-1):continue
         assert (n*u*v+n+S-1)//(n+S)==r
         B=bound(r,t,S,d,lo,hi);G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
         # older bound: only fully solved components, plus unused labels; also one-row saturated sum bound
         old=(max(0,r-t*hi[1]//hi[0]))*d
         p=S//d;e=S-p*d;overflow=max(0,n-p*t)
         # r/t <= 1+S/d, overflow<=t, rank of p+2 labels saturated
         old2=overflow*(d-e)
         old=min(old,old2)
         assert B<=old,(u,v,n,r,t,d,lo,hi,B,old)
         C['formats']+=1;C['partition_full']+=B==0;C['new_rounded_full']+=B<G;C['old_rounded_full']+=old<G
         C['strict_bound_improvement']+=B<old;C['new_rounded_not_partition']+=0<B<G
         C['new_rounded_not_old']+=B<G<=old
         if B<G<=old and len(samples)<15:samples.append((u,v,n,r,t,d,lo,hi,B,G,old))
         if 0<B<G and len(improved)<12:improved.append((u,v,n,r,t,d,lo,hi,B,G,old))
    print('arithmetic',umax,vmax,dict(C));print('new rounding vs old',samples);print('rounding only',improved)
if __name__=='__main__':run()

if __name__=='__main__':
    # Exact perfect family, all j>=1 (the proof is symbolic).
    for j in range(1,501):
        u=v=6*j+3;S=2*u-2;d=u+2;D=3*u;r=u*(u-3)
        n=2*(u-3)*(u-1)//3;t=r-n
        assert 4<=u<=v<=n<=(u-1)*(v-1) and 0<t<n and r==u*v-S-d
        assert n*u*v==r*(n+S) and r*d==t*D
        lo,hi=neighbors(u,S,d);assert lo==(j+1,3*j+2) and hi==(2*j+1,6*j+1)
        B=bound(r,t,S,d,lo,hi);G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
        assert B==8*j and G>B and gcd(S,d)==1 and D>u
        assert (S//d)*t<n and t*hi[1]<r*hi[0]
    print('perfect square-small-axis family j=1..500 PASS')

    # Exhaustive dynamic programming in the precise disjoint block menu.
    # Include unsupported labels and spare equations, for comparison with the formula.
    from functools import lru_cache
    C=0
    for u in range(4,9):
     for S in range(2*u-2,2*u+4):
      for d in range(2,S-1):
       D=S+d;lo,hi=neighbors(u,S,d);rmax=20
       @lru_cache(None)
       def opt(r,t):
        if r==0:return 0
        if t==0:return r*d
        best=min(opt(r-1,t)+d,opt(r,t-1))
        for l in range(1,r+1):
         for k in range(1,min(l,t)+1):
          if k!=1 and l>u:continue
          best=min(best,opt(r-l,t-k)+max(0,l*d-k*D))
        return best
       for r in range(1,rmax+1):
        for t in range((r*d+D-1)//D,r+1):
         assert bound(r,t,S,d,lo,hi)==opt(r,t),(u,S,d,r,t,lo,hi)
         C+=1
    print('exact menu DP comparisons',C,'PASS')

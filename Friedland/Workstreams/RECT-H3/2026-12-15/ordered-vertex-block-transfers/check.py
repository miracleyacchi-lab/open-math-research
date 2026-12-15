# Run with baseline.py copied verbatim from partial-packet-hessian-deficit/check.py at
# commit 70ca1ae4584ce2f85b81c1b78cf43b9d3accbb69.
from collections import Counter
from functools import lru_cache
from baseline import test

@lru_cache(None)
def profile(t,Y):
    dp=[0]+[-10**9]*t
    result=[0]
    for d in range(1,t):
        nd=[-10**9]*(t+1)
        for v in range(t):
            if dp[v]<0:continue
            for h in range(1,t-v+1):
                n=t-v
                nd[v+h]=max(nd[v+h],dp[v]+min(Y,h*(2*n-h-1)))
        result.append(max(result[-1],nd[t]));dp=nd
    return tuple(result)

def split(a,b,c,exhaustive=False):
    L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);K=r-g*c;S=K*L-c*Y
    k=next((k for k in range(1,a) if k*(L-k)>=r),a)
    if k==a or g<2 or not Y:return None
    A=a-g;B=b-g;u=g+1;C=g*(g+1)
    q=max((A//u)*((B-g)//u),((A-g)//u)*(B//u),(A//u)*(B//u)-1)
    if q<1:return None
    p=profile(u,Y);best=K*(L-k)-S;opt=(0,0,0,0)
    for d in range(1,g+1):
        maxs=min(K,c//(d+1));cand={0,maxs,min(maxs,c//(d+2)),min(maxs,c//(d+2)+1)}
        for s in (range(maxs+1) if exhaustive else cand):
            h=min(s,max(0,c-(d+1)*s)) if d<g else 0
            gain=(s-h)*p[d]+h*p[min(g,d+1)]
            eta=s*max(L-Y,C)-gain
            val=eta+(K-s)*(L-k)-S
            if val<best:best=val;opt=(s,d,h,eta)
    return best,opt,g,Y

if __name__=='__main__':
    counts=Counter();by=Counter();perfect=[]
    for a in range(4,26):
        for b in range(a,51):
            for c in range(b+1,(a-1)*(b-1)):
                counts['all']+=1
                z=split(a,b,c)
                if z is None:continue
                old=test(a,b,c)[1];new,opt,g,Y=z
                counts['applicable']+=1
                if new<old:
                    counts['improved']+=1
                    if old>0>=new:
                        counts['new']+=1;by[g]+=1
                        L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
                        if r*L==c*E:perfect.append((a,b,c))
    print(counts,by,perfect)

# Observed local scan: all 295020, applicable 114103, improved 21240,
# new 42; by g={3:6,4:17,5:4,6:15}; perfect=[(10,10,12)].
# This is comparison to the pinned baseline only.

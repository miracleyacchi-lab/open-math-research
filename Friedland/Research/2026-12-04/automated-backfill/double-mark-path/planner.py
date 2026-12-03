"""Exact path-capacity/cluster partition planner.  All integers, no rank claims by search alone."""
from bisect import bisect_right
from collections import Counter
from coverage import ceildiv,candidate
from previous_coverage import old,new,pencil

def path_options(a,b,d,v,r):
    """m -> (L, minimum-path orientation, exact column count)."""
    if a<7 or not 2<=v<=2+(a-6)//2:return {}
    n,w=divmod(d,v); assert n>=1
    out={}; L=ceildiv(d,v)
    if L+3<=b and 2*L+1<=r:out[1]=(L,[(0,0)],L+3)
    if not w:return out
    intervals=sorted((eta*(a-2)+l*v,eta,l) for eta in (0,1) for l in range(n+1))
    ends=[x+w-1 for x,_,_ in intervals];dp=[{0:(0,[])}]
    for j,(x,eta,l) in enumerate(intervals):
        prev=bisect_right(ends,x-1,0,j);D=dict(dp[-1]);cost=int(l>0)+int(l<n)
        for cnt,(u,choice) in dp[prev].items():
            z=u+cost
            if cnt+1 not in D or z<D[cnt+1][0]:D[cnt+1]=(z,choice+[(eta,l)])
        dp.append(D)
    for m,(u,ori) in dp[-1].items():
        if m<2:continue
        L=ceildiv(m*d,v); cols=L+u+m+2
        if cols<=b and 2*L+m<=r:out[m]=(L,ori,cols)
    return out

def partition_dp(options,emax):
    """Minimum bin count for every 0<=e<=emax; store last cluster size."""
    inf=10**20;f=[0]+[inf]*emax;last=[0]*(emax+1)
    for e in range(1,emax+1):
        for m,(L,_,_) in options.items():
            if m<=e and f[e-m]+L<f[e]:f[e]=f[e-m]+L;last[e]=m
    return f,last

def unpack(last,e):
    out=[]
    while e:
        m=last[e];assert m>0;out.append(m);e-=m
    return out

def scan():
    C=Counter();examples=[];seen=set()
    for a in range(7,31):
        for b in range(a,61):
            h=a+b-2;R=(a-1)*(b-1)
            for v in range(2,3+(a-6)//2):
                d=h-v;r=R+1-d
                if not 1<=r<R:continue
                cmax=min(R,r*h//(a*b-r));cmin=max(b,(r-1)*h//(a*b-r+1)+1)
                emax=2*cmax-r
                if emax<1:continue
                opts=path_options(a,b,d,v,r);f,last=partition_dp(opts,emax)
                for c in range(cmin,cmax+1):
                    k=r-c;e=2*c-r
                    if k<=0 or e<=0 or e*d<=2*k or d<=v or f[e]>k:continue
                    C['exact_planner']+=1
                    if candidate(a,b,v,d,k,e,r):continue
                    C['extra_vs_conservative']+=1
                    if old(a,b,v,d,k,e) or new(a,b,v,d,k,e,r):continue
                    C['extra_vs_all_three']+=1
                    if c==cmax:C['plateau_extra']+=1
                    if r*(h+c)==a*b*c:C['perfect_extra']+=1
                    z=tuple(sorted(Counter(unpack(last,e)).items()))
                    if len(examples)<12 and z not in seen:
                        examples.append((a,b,c,r,d,v,k,e,f[e],z));seen.add(z)
    print(C);print('examples',examples)
if __name__=='__main__':scan()

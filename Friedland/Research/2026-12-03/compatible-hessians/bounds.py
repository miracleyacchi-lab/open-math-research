"""Integer evaluation of the proved dimension inequalities (not a rank solver)."""
from itertools import combinations

def ceildiv(a,b): return (a+b-1)//b

def minrank(u,v,r):
    """Lowest possible nonzero matrix rank after r general scalar pair evaluations."""
    if u*v<=r:return None
    l,h=1,min(u,v)
    while l<h:
        k=(l+h)//2
        if k*(u+v-k)>r:h=k
        else:l=k+1
    return l

def B(h,ds):
    k=[min(x,h//2) for x in ds]
    if sum(k)<h:return -1
    return sum(x*y+y*(h-y)-y*(y+1)//2 for x,y in zip(ds,k))-h*(h-1)//2

def hbound(ds,budget):
    # No monotonicity assumption about B(h) is needed.
    return next((h for h in range(1,sum(ds)+1) if B(h,ds)>budget),None)

def previous(d,r):
    ds=tuple(x-1 for x in d);D=sum(ds);M=r-1
    rho=[minrank(ds[(i+1)%3],ds[(i+2)%3],M) for i in range(3)]
    if any(x is None for x in rho):return None
    joint=[]
    for i,x in enumerate(ds):
        y,z=[ds[j] for j in range(3) if j!=i];lo=max(rho[j] for j in range(3) if j!=i)
        if r>=x+min(y,z):lo=max(lo,2)
        if lo>=2:
            lo2=next((k for k in range(lo,min(x,y+z)+1) if k*(D-k)>2*M),None)
            if lo2 is None:return None
            lo=lo2
        joint.append(lo)
    tri=any(rho[i]>=3 and joint[i]>=2 for i in range(3)) or (min(rho)>=2 and r>=D)
    h=hbound(ds,3*M) if tri else 0
    if h is None:return None
    old=max(1+2*max(joint),1+h)
    if min(rho)==max(rho) and rho[0]%2: old=max(old,2*rho[0]+2)
    return old

def doubled_prefix(ds,r,lamb,i,t):
    # Maximum k with the doubled-overlap sufficient test at every size <=k.
    x=ds[i]; y,z=[ds[j] for j in range(3) if j!=i]
    ranks=[lamb[j] for j in range(3) if j!=i]
    lmin,lmax=min(ranks),max(ranks)
    L=2*x+y+z
    ans=0
    for k in range(1,t):
        w=2*k-2;M=r-k
        if w>=lmin or w>=x or M<L or lmax*(M-L)<w*(M+x-w):break
        ans=k
    return ans

def compatible(d,r,refine=True):
    """New necessary Hessian dimension budget. Returned bound on p_r is conditional on K_r!=0."""
    ds=tuple(x-1 for x in d)
    lamb=tuple(minrank(d[(i+1)%3],d[(i+2)%3],r) for i in range(3))
    if any(x is None for x in lamb):return None
    u,v,w=sorted(lamb)
    T=min(min(d)-1,u,v//2,w//3)
    result=(0,0,0,(),lamb) # threshold, number of marks, overlap, doubled prefixes, ranks
    for t in range(2,T+1):
        prefs=tuple(doubled_prefix(ds,r,lamb,i,t) for i in range(3)) if refine else (0,0,0)
        overlap=sum((d[i]-t)*sum(max(k,2*min(k,prefs[i])) for k in range(1,t)) for i in range(3))
        budget=(3*t*(r-t)+overlap)//t
        if budget>result[0]:result=(budget,t,overlap,prefs,lamb)
    return result

def bound(d,r):
    old=previous(d,r)
    if old is None:return None
    c=compatible(d,r)
    if c is None:return None
    b,t,O,prefs,lamb=c
    if t==0:return old,old,c
    h=hbound(tuple(x-1 for x in d),b)
    if h is None:return None
    return old,max(old,h+1),c

if __name__=='__main__':
    for a,b,c in [(20,20,20),(30,30,30),(40,40,40),(60,60,60),(100,100,100),(30,40,50),(30,60,90),(60,70,100),(20,30,60),(15,20,30)]:
        d=(a,b,c);r=ceildiv(a*b*c,sum(d)-2);print(d,r,bound(d,r))

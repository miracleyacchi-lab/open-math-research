from functools import lru_cache
from itertools import product

@lru_cache(None)
def mincost(S,G):
    # exact smallest label count for even S, max group G
    # note cache only S up to L for scanned cases
    tab=[None]*(S//2+1);tab[0]=()
    for j in range(1,len(tab)):
        tab[j]=min((tab[j-g*(g-1)//2]+(g,) for g in range(2,G+1) if g*(g-1)//2<=j),key=lambda x:(sum(x),max(x),len(x)))
    return tab[-1]

def budget(a,m):
    L=2*m-2;r=(a*m*m+a+L-1)//(a+L);v=m*m-r;sig=r*L-a*v;eps=v%2
    ns=[b*v//L for b in range(3,a,2)]+[r]
    k=[ns[0]]+[ns[i]-ns[i-1] for i in range(1,len(ns))]
    S=[b*v-n*L+eps for b,n in zip(range(3,a,2),ns)]+[0]
    assert sum(k)==r and all(0<=x<=L and x%2==0 for x in S)
    return r,L,v,sig,k,S

def upper(k,u,G,h):
    # Rank <= h locus upper bound with repeated-mark groups of size <=G
    assert h>=0
    best=0
    for c in range(min(k,h)+1):
        # upper bound for dim rank c top-left blocks, including zero diagonals
        head=(2*G-1)*c if G>1 else 0
        if G==1 and c:continue
        n=k-c
        for x in range(min(n,u,h-c)+1):
            for y in range(min(n,u,h-c-x)+1):
                z=min(u-x,u-y,h-c-x-y)
                d=head+2*c*u + x*(n+u-x)+y*(n+u-y)+u*(x+y)-x*y+z*(2*u-x-y-z)
                best=max(best,d)
    return best
upper=lru_cache(None)(upper)

def triple_gate(m,r0,h):
    if r0>=h*(2*m-h):return True
    D=max(h*(2*m-h)+4,h*(2*m-2-h)+2*m-2)
    return 2*(r0-m)>=D or (r0>=4*m-4 and 3*(r0-m)>=D)

def verify(a,m,improve=True,detail=False,Gcap=6,triple_p=None,pair_p=None):
    r,L,v,sig,k,S=budget(a,m)
    if not (m<=k[0] and 2*k[0]<=3*m-2):return None
    if any(not 2<=n<m for n in k[1:]):return None
    # dynamic program over exact incoming group size G; keep one path
    paths={1:[]}
    for i,(n,s) in enumerate(zip(k,S)):
        opts=[()] if not s else sorted(set(mincost(s,G) for G in range(2,Gcap+1)),key=lambda g:(max(g),sum(g)))
        nexts={}
        for gs in opts:
            B=sum(gs);G=max(gs,default=1);r0=r-B
            if r0<n or i==0 and s and r0<3*m+2:continue
            if s and B>k[i+1]:continue
            h=2*G+(2 if i==0 else 0)-2
            if triple_p is not None and i==0: h=triple_p(G)-1
            if pair_p is not None and i>0: h=pair_p(G)-1
            if s and h>=m:continue
            if i==0 and s and not (r0>=h*(2*m-h) or improve and triple_gate(m,r0,h)):continue
            for prev,path in paths.items():
                if i:
                    u=m-n;E=r0-n
                    if E<(u+prev)**2-prev:continue
                    if s and not (r0>=h*(2*m-h) or improve and E>=upper(n,u,prev,h)):continue
                nexts[G]=path+[(i,n,s,B,G,prev,gs)]
        if not nexts:return None
        paths=nexts
    return next(iter(paths.values())) if detail else True

if __name__=='__main__':
    for a in range(15,52,2):
        bad=[m for m in range(a,2*a) if verify(a,m) is None]
        print(a,len(bad),bad[:15],flush=True)

def flexible(a,m,cap=6,details=False):
    r,L,v,sig,_,_=budget(a,m);eps=v%2
    # state after each block: (c,N,G,B), path. c consumes slack monotonically.
    states={(eps,0,1,0):[]}
    for i,b in enumerate(range(3,a+1,2)):
        last=b==a;states2={}
        for (oldc,oldN,oldG,oldB),path in states.items():
            for c in ([sig] if last else range(oldc,sig+1,2)):
                N=(b*v+c)//L;k=N-oldN;S=(b*v+c)%L
                if oldB>k:continue
                if i==0:
                    if not(m<=k and 2*k<=3*m-2):continue
                elif not(2<=k<m):continue
                for gs in ([()] if S==0 else sorted(set(mincost(S,G) for G in range(2,cap+1)),key=lambda q:(max(q),sum(q)))):
                    G=max(gs,default=1);B=sum(gs);r0=r-B
                    if r0<k or not last and B>=m:continue
                    h=2*G+(2 if i==0 else 0)-2
                    if i==0:
                        if S and not(r0>=3*m+2 and (triple_gate(m,r0,h))):continue
                    else:
                        u=m-k;E=r0-k
                        if E<(u+oldG)**2-oldG:continue
                        if S and not (r0>=h*(2*m-h) or E>=upper(k,u,oldG,h)):continue
                    key=(c,N,G,B)
                    if key not in states2:states2[key]=path+[(i,k,c,S,B,G,oldG,gs)]
        if not states2:return None
        # Pareto: among same N,G, lower c and B are better for future. We keep all for audit simplicity.
        states=states2
    return next(iter(states.values())) if details else True

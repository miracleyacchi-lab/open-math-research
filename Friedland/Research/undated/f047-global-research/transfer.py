"""F047: exact integer allocation for hierarchical multi-target cross transfer."""
from math import ceil
from collections import defaultdict

def ceildiv(x,y):return -(-x//y)

def allocation(a,b,c,r,check=True):
    """Return balanced source allocations in units of unordered pairs, or None.
    Uses relay of two destinations, at most one high source per injected amount.
    The rectangular certificate is sufficient only, not a necessary rank condition.
    """
    m,t=divmod(r,c);L=c-t
    if m<2 or L<3 or t<2 or 2*(m+1)>min(a,b):return None
    s=a+b-2;d=a*b-r;S=m*(m-1)//2;U=m*(m+1)//2
    E=max(0,ceildiv(d-m*s,2))
    DH=max(0,d-(m+1)*s+m*(m+1));H=U-ceildiv(DH,2)
    if H<0 or (E and (H==0 or t*H<L*E)):return None
    if E and E%H and H-1>S:return None
    # Coarse uniform box condition: one box for each distinct incoming source.
    cap=((a-m)//(m+1))*((b-m)//(m+1))
    need=1 if E==0 else (1+E//H if E%H==0 else 3+ceildiv(E,H))
    if cap<need:return None
    if not check:return True
    sizes=[m]*L+[m+1]*t
    route=[defaultdict(int) for _ in sizes]
    amounts=[0]*L;hs=[]
    if E:
        B=[i*E//H*H for i in range(L)]+[L*E]
        for i in range(L):
            q,rem=divmod(B[i+1]-B[i],H)
            hs.extend([(i,H)]*q)
            if rem:hs.append((i,rem))
            amounts[i]=B[i+1]-B[i]
        assert len(hs)<=t
    else:B=[0]*(L+1)
    z=[i*E-B[i] for i in range(L+1)];C=max(z)
    # source j -> targets j+1,j+2; w_j=C-z[(j+2)%L]
    for j in range(L):
        w=C-z[(j+2)%L];assert 0<=w<=S
        if S-w:route[j][(j+1)%L]+=S-w
        if w:route[j][(j+2)%L]+=w
    for j in range(t):
        take=0
        if j<len(hs):
            h,take=hs[j];route[L+j][h]+=take
        assert take<=H
        if U-take:route[L+j][L+(j+1)%t]+=U-take
    # Exact proof-certificate checks, independent of coarse bound.
    inc=[[] for _ in sizes]
    for g,targets in enumerate(route):
        assert len(targets)<=2 and g not in targets
        assert sum(targets.values())==sizes[g]*(sizes[g]-1)//2
        for h,n in targets.items():inc[h].append((g,n))
    for h,mh in enumerate(sizes):
        D=max(0,(a-mh)*(b-mh)-(r-mh))
        assert sum(2*n for g,n in inc[h])>=D
        assert len(inc[h])<=((a-mh)//(m+1))*((b-mh)//(m+1))
    return sizes,[dict(v) for v in route],dict(E=E,H=H,S=S,U=U,cap=cap,need=need,relay_max=C,used_high=len(hs))

def family(K,j,m):
    assert K>=2 and 1<=j<K and m>=4*K+5
    a=2*(m*K+j);b=a+(2-2*a)%(2*K);u=(a+b-2)//K;L=2*b-u
    c=K*L;r=(m*K+j)*L
    assert (a+b-2)==K*u and u in (4*m+2,4*m+4)
    assert a<=b<=c<=(a-1)*(b-1) and r*(a+b+c-2)==a*b*c
    assert r%c and r//c==m
    return a,b,c,r

# A tree is either a leaf label (int) or (destination,left,right).
# A leaf will inherit 0/1 at every depth, so pair LCA determines its leading difference.
def edges(tree):
    if isinstance(tree,int):return [tree],[]
    h,l,r=tree;L,A=edges(l);R,B=edges(r)
    return L+R,A+B+[(i,j,h) for i in L for j in R]

def tree2(labels,demands):
    assert len(demands)<=2 and sum(demands.values())==len(labels)*(len(labels)-1)//2
    if len(labels)<=1:return labels[0]
    items=list(demands.items());h,q=items[0];h2=items[-1][0]
    cur=labels[-1]
    # Greedy select cut weights in decreasing order, then build chain.
    choices={}
    for k in range(len(labels)-1,0,-1):
        if k<=q:choices[k]=h;q-=k
        else:choices[k]=h2
    assert q==0
    for k in range(1,len(labels)):
        cur=(choices[k],labels[-k-1],cur)
    return cur

def tree3(labels,demands):
    demands={h:q for h,q in demands.items() if q}
    m=len(labels)
    assert len(demands)<=3 and sum(demands.values())==m*(m-1)//2
    if m==1:return labels[0]
    if len(demands)<=2:return tree2(labels,demands)
    h=max(demands,key=demands.get);q=demands[h]
    if m>=6:
        assert q>=m-1
        dem=dict(demands);dem[h]-=m-1
        return (h,labels[0],tree3(labels[1:],dem))
    if m==5:
        # All positive triples totaling 10. The only problematic remainder
        # after a 4-edge cut is (2,2,2); use a 2-by-3 root in that case.
        dem=dict(demands);dem[h]-=4
        if sorted(dem.values())==[2,2,2]:
            others=[k for k in demands if k!=h]
            return (h,(others[0],labels[0],labels[1]),(others[1],labels[2],(others[0],labels[3],labels[4])))
        return (h,labels[0],tree3(labels[1:],dem))
    if m==4:
        vals=sorted(demands.values());assert vals in ([1,1,4],[1,2,3])
        if vals==[1,1,4]:
            others=[k for k in demands if k!=h]
            return (h,(others[0],labels[0],labels[1]),(others[1],labels[2],labels[3]))
        by={q:h for h,q in demands.items()}
        return (by[3],labels[0],(by[2],labels[1],(by[1],labels[2],labels[3])))
    raise ValueError('three-way split not guaranteed at this size')

def trees_for(sizes,route):
    groups=[];trees=[];a=0
    for m,dem in zip(sizes,route):
        labs=list(range(a,a+m));a+=m;groups.append(labs)
        trees.append(tree2(labs,dem) if len(dem)<=2 else tree3(labs,dem))
    return groups,trees

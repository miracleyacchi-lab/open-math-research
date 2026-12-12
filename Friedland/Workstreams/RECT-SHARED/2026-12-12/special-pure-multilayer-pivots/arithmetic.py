from collections import Counter
def plan(n,m,k,s,l):
    if n<=1:return False
    q,H=divmod(m,n)
    if q<2 or H<=q:return False
    R=l-q*k
    for h in range(1,min(k//3,R//3)+1):
        p0,rem=divmod(k,h);ps=[p0]*(h-rem)+[p0+1]*rem
        if min(ps)<3 or max(ps)>n:continue
        ds=[min(4*(q-1),p,p*(m+2)//(n-1)-q*p,p*(H-q)//(H+1)) for p in ps]
        if min(ds)>=3 and sum(ds)>=R and sum(min(q*p//2,n-p) for p in ps)>=s:return True
    return False
C=Counter()
for b in range(5,401):
    for c in range(b+1,2*b-2):
        r=(3*b*c+b+c)//(b+c+1);n,m,k,s,l=2*b-r,r-b,r-c,c-b,2*c-r
        C["total"]+=1
        if not plan(n,m,k,s,l):continue
        C["gate"]+=1
        one=m//n*(k+2)>=l-1
        c1=min((m+2)//(n-1),(n-3)//2);c2=min(2*(m+2)//(n-1),(n-8)//3)
        pair=c1>=1 and l<=k//2*max(2*c1,c2 if c2>=3 else 0)+k%2*c1
        if not(one or pair):
            C["beyond_one_two"]+=1
            if 2*s>k:C["beyond_prior_conic"]+=1
print(C)

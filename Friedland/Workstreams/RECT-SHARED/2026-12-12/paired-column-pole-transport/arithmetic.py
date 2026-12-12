from collections import Counter
C=Counter()
for b in range(5,401):
    for c in range(b+1,2*b-2):
        r=(3*b*c+b+c)//(b+c+1)
        n,m,k,l=2*b-r,r-b,r-c,2*c-r
        old=m//n*(k+2)>=l-1
        if n<=1:
            single=pair=False
        else:
            c1=min((m+2)//(n-1),(n-3)//2)
            c2=min(2*(m+2)//(n-1),(n-8)//3)
            single=c1>=1 and l<=k*c1
            pair=c1>=1 and l<=k//2*max(2*c1,c2 if c2>=3 else 0)+(k%2)*c1
        C[old,single,pair]+=1
print(C)
print("union",sum(v for (o,s,p),v in C.items() if o or p))

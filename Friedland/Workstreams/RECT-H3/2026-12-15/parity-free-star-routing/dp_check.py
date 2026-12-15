from check import dp_cost
from itertools import combinations
n=0;strict=0;example=None
for t in range(1,9):
 for mask in range(1<<(t-1)):
  stars=tuple(i for i in range(t-1) if mask>>i&1)
  e=sum(2*(t-1-i) for i in stars)
  for r in range(1,2*t+2):
   c=dp_cost(t,r,stars)
   old=t+e-min(e,max(0,2*t-r)**2//4)
   assert old<=c<=t+e,(t,r,stars,old,c)
   if len(stars)==1:
    l=t-1-stars[0]
    opts=[2*r+l,r+l*(1+(r>=2))]
    if r>=2:opts.append(1+l*(2+(r>=3)))
    assert c==min(opts)+t-l-1
   if mask==(1<<(t-1))-1:
    assert c==t*t-max(0,2*t-r)**2//4 if r<=2*t else c==t*t
   n+=1
   if c>old:
    strict+=1
    if example is None:example=(t,r,stars,old,c)
print('exact DP vs previous bounds',n,'strict enhancements',strict,'first',example)
# independent brute enumeration over GF(2), checking feasible rank-state paths and
# exact point count by transition cardinalities, not extrapolating codimension
from itertools import product
def brute(t,r,stars):
    vs=list(product(range(2),repeat=r));pairs=list(product(vs,repeat=2))
    def dot(x,y):return sum(a*b for a,b in zip(x,y))%2
    total=0
    for z in product(pairs,repeat=t):
        if any(dot(x,y) for x,y in z):continue
        if any(dot(z[i][0],z[j][1]) or dot(z[j][0],z[i][1]) for i in stars for j in range(i+1,t)):continue
        total+=1
    return total
def rec(t,r,stars,q=2):
    d={(0,0):1}
    for i in range(t):
        nd={}
        for (p,s),v in d.items():
            k=r-p-s
            def add(a,b,z):nd[a,b]=nd.get((a,b),0)+v*z
            if i not in stars:
                add(p,s,q**(p+s)*(q**k+(q**k-1)*q**max(0,k-1)))
            else:
                f=q**(p+s)
                add(p,s,f)
                if k>=1:
                    add(p+1,s,f*(q**k-1));add(p,s+1,f*(q**k-1))
                if k>=2:add(p+1,s+1,f*(q**k-1)*(q**(k-1)-1))
        d=nd
    return sum(d.values())
m=0
for t in range(1,4):
 for r in range(1,4):
  for mask in range(1<<(t-1)):
   S=tuple(i for i in range(t-1) if mask>>i&1)
   assert brute(t,r,S)==rec(t,r,S)
   m+=1
print('independent exhaustive GF(2) point counts',m)

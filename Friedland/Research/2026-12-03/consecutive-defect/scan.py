from math import gcd,lcm
n=imp=closed=cp=0
for a in range(4,21):
 for b in range(a,41):
  for c in range(b,min(100,(a-1)*(b-1))+1):
   N=a*b*c; d=a+b+c-2; r=(N+d-1)//d
   if r-2<c: continue
   def L(t): return lcm(gcd(a,t),gcd(b,t),gcd(c,t))
   def U(t):
    m,k=divmod(t,c)
    def q(j): return max(0,max(0,a-j)*max(0,b-j)-t+j)
    return ((c-k)*q(m)+k*q(m+1))//L(t)*L(t)
   H,V,W=map(U,(r,r-1,r-2))
   out=0
   for x in range(L(r),H+1,L(r)):
    low=max(x,N-(r-1)*d)
    high=min(V,x+d,(W+x)//2)
    if (low+L(r-1)-1)//L(r-1)*L(r-1)<=high: out=x
   n+=1
   if out<H:
    imp+=1
    if out==0:
     closed+=1; cp+=L(r)==1
     print(a,b,c,r,H,V,W)
print(n,imp,closed,cp)
# Expected from independently executed JS: 33416 168 1 0

"""Non-authoritative search for scaled and mixed cells, for later formal verification."""
from extended37 import *
from functools import lru_cache
@lru_cache(None)
def divisors(d):
 return tuple(i for i in range(1,d+1) if d%i==0)
@lru_cache(None)
def chart(a,Q,P,B=64):
 if P<=Q:return
 gcd=math.gcd(Q,P)
 best=None
 for t in divisors(gcd):
    q,p=Q//t,P//t
    s=p-q
    if q>a and s+2>a:continue
    if q>q*a-p:continue
    for d in range(a-2,0,-q):
        k=(a-2-d)//q
        if q*(d+2)<p:continue
        for g in divisors(d):
            if s*t%g:continue
            e=d//g;m=s*t//g
            nmax=Q//m
            H=(d+1)*e+m
            nmin=(Q+d+H-1)//H
            if not 1<=nmin<=nmax:continue
            for N in range(p//q+1,B//(e*nmin)+1):
                T=(N*q-p)*g
                if T%s:continue
                X=T//s;W=e*X
                if W>B:break
                if not nmin*N<=X<=nmax*N:continue
                if k and (W<q or q+p>W*q):continue
                n,v=divmod(X,N);u=N-v
                assert u*(Q-m*n)+v*(Q-m*(n+1))==P and W==u*(e*n)+v*(e*(n+1))
                info=(W,q,p,t,e,g,m,n,u,v,k)
                if best is None or info<best:best=info
                break
 return best
def allcells(a,b,c,r):
 col={}
 for q in range(1, min(c, 65)+1):
    x=wider(a,b,r,q)
    y=wider(b,a,r,q)
    if x or y:
      p,f=x or y
      col[q]=p,f+('T' if not x else '')
      continue
    p=(q*(a*b-r)+a+b-3)//(a+b-2)
    for i,j in ((a,b),(b,a)):
      rec=chart(i,q,p)
      if rec is not None and rec[0]<=j:
        col[q]=(p,'S' if i==a else 'ST')
        break
 return sorted(((q,p,f) for q,(p,f) in col.items()),key=lambda x:(x[1]/x[0],x[0]))
def pick(a,b,c,r):
 col=allcells(a,b,c,r)
 for idx,(q,p,g) in enumerate(col):
    for u,v,f in col[idx:]:
        d=math.gcd(q,u)
        if c%d:continue
        m=(c//d)*pow(u//d,-1,q//d)%(q//d)
        n=(c-u*m)//q
        if n>=0 and n*p+m*v<=r:return (q,p,n,g,u,v,m,f)
if __name__=='__main__':
 n=m=0
 all0={tuple(map(int,l.split(',')[:3])) for l in open('work/pairs37.csv')}
 cnt=Counter()
 with open('work/dual37.csv','w') as f:
  for a,b,t,R,lo in points():
    if (a,b,t) in all0:continue
    x=pick(a,b,t,R)
    if not x:continue
    n+=1;m+=t-lo+1
    cnt[x[3],x[7] if x[6] else '-']+=1
    print(a,b,t,R,lo,*x,sep=',',file=f)
 print(n,m,cnt.most_common(30),chart.cache_info())

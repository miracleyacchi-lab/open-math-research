#!/usr/bin/env python3
# Combined exact integer checks and comparison with prior sufficient criteria.
def ceildiv(a,b): return -(-a//b)
def starts(d,k,cap):
    s=d+1; n=2*s; Q=d*d-k; c=2*k; H=c*(d-1)
    m0=ceildiv(s*d*d,k)-d
    lo=max(m0,d+n*s,d+n*max(0,ceildiv(Q-cap,c)))
    hi=max(lo,d+n*max(s,ceildiv(Q,c)))
    def good(m):
        b,q=divmod(m-d,n)
        e0=max(0,Q-c*b);e1=max(0,Q-c*(b+1))
        return b>=s and e0<=cap and (n-q)*e0+q*e1<=H
    assert good(hi)
    while lo<hi:
        mid=(lo+hi)//2
        if good(mid):hi=mid
        else:lo=mid+1
    assert good(lo)
    if lo>m0: assert not good(lo-1)
    return lo

def prior_B(d,k):
    s=d+1; c=2*k
    return d+(2*s-2)*max(s,ceildiv(d*d-k,c))+max(s,ceildiv(d*d-k*k,c))+max(s,ceildiv((d-k)**2,c))

def plan(d,K):
 s=d+1;n=2*s;N=s*d*d;Q=d*d-K;c=2*K;H=c*(d-1)
 m=ceildiv(N,K)-d;W=m-d;b,R=divmod(Q,c);q=W-n*b
 assert m>=2*s and b>=s
 assert m==ceildiv(N,K)-d and ceildiv(N,m+d)==K
 assert n*Q-c*W==H-2*(K*(m+d)-N)
 if q<=0:
  t=-q;assert t<=n and (not t or b-1>=s)
  es=[R+c]*t+[R]*(n-t)
  assert sum(es)<=H and max(es)<=2*d-3
  assert t*(b-1)+(n-t)*b==W
  return m, 'short',b,R,q
 assert 0<q<=s and R>=K and R<2*K
 assert 2*q<=n
 es=[R-K]*(2*q)+[R]*(n-2*q)
 assert sum(es)<=H and min(es)>=0 and max(es)<=d-1
 assert q*(b+1)+(n-q)*b==W
 return m,'reserved',b,R,q

def main():
 count={'short':0,'reserved':0};checks=0
 for d in range(4,501):
  for K in range(1,(d-2)//2+1):
   m,branch,*_=plan(d,K);count[branch]+=1;checks+=1
 print('d=4..500 all 1<=K<=floor((d-2)/2)',checks,count)
 counts=dict(plateaus=0,old_whole=0,new_whole=0,extra_whole=0,extra_widths=0)
 for d in range(4,100):
  s=d+1;N=s*d*d
  for K in range(2,(d-2)//2+1):
   m,branch,*_=plan(d,K);last=ceildiv(N,K-1)-d-1
   old=max(m,min(starts(d,K,d-1),prior_B(d,K)))
   counts['plateaus']+=1;counts['old_whole']+=old==m;counts['new_whole']+=1;counts['extra_whole']+=old>m;counts['extra_widths']+=min(old,last+1)-m
 print('d=4..99 K>=2, against union prior Theorem B + balanced old kernel bound',counts)
 for a in (10,12,14,16,18,20,26,32,50,100,200,1000):
  s=a//2;d=s-1;k=(d-2)//2;N=s*d*d
  print('a',a,'Kmax',k,'old K1 threshold',N-d,'new tail',ceildiv(N,k)-d)
 print('ALL_FULL_PLATEAU_ARITHMETIC_PASS')
if __name__=='__main__':main()

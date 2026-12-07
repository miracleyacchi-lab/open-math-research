from arithmetic import cd, interval, r, test
from verify import boundary_plan,high_plan

def audit(d,K):
 s=d+1;n=2*s;Q=d*d-K;c=2*K;H=c*(d-1);N=s*d*d
 m=cd(N,K)-d;W=m-d;b,R=divmod(Q,c);q=W-n*b
 assert r(2*s,m)==s*W+K and cd(N,m+d)==K
 assert n*Q-c*W==H-2*(K*(m+d)-N)
 assert b>=3
 if q<=0:
  assert -q<=d-1 and b-1>=2
  assert (n+q)*R-q*(R+c)<=H
  assert R+(c if q<0 else 0)<=2*d-3
 else:
  assert 2<=q<=b and K<=R<c
  assert n*R<=H+c*q and c*q<=Q and 2*R<=H
 return q>0

def main():
 plans=pooled=extra=high=0
 for d in range(4,501):
  for K in range(1,d//2+1):
   pooled+=audit(d,K);plans+=1
  K,m,bs=high_plan(d);lo,hi=interval(d,K)
  assert lo<=m<=hi and test(d,K,m) and sum(bs)==m-d
  assert r(2*d+2,m)==(d+1)*(m-d)+K
  assert hi+1==interval(d,d//2)[0]
  assert m==(2*d*d+d-4 if d%2==0 else 2*d*d+d-2)
  old=interval(d,(d-2)//2)[0];extra+=old-m;high+=hi-m+1
 print('COMPLETE_PLATEAU_PLANS',plans,'pooled',pooled,'short_or_exact',plans-pooled)
 print('d4..500 extra formats compared to prior small-K theorem',extra,'high K formats',high)
 for a in (10,12,14,16,18,20,26,32,50,100,200,1000):
  d=a//2-1;K,m,_=high_plan(d);old=interval(d,(d-2)//2)[0];print('a',a,'previous',old,'complete new tail',m)
 print('ALL_COMPLETE_ARITHMETIC_PASS')
if __name__=='__main__':main()

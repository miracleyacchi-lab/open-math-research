from math import ceil

def cd(x,y): return -(-x//y)
def r(a,m):return cd(a*m*m,a+2*m-2)
def interval(d,K):
    N=(d+1)*d*d
    return cd(N,K)-d,cd(N,K-1)-d-1 if K>1 else None

def test(d,K,m):
    s=d+1;n=2*s;Q=d*d-K;H=2*K*(d-1);c=min(2*K,d)
    b,q=divmod(m-d,n)
    e0=max(0,Q-c*b);e1=max(0,Q-c*(b+1))
    return b>=2 and (e0<=2*d-3 or q==n) and (n-q)*e0+q*e1<=H

def start(d,K):
    lo,hi=interval(d,K);lo=max(lo,2*(d+1));hi=hi if hi is not None else d+2*(d+1)*cd(d*d-K,min(2*K,d))
    if hi<lo or not test(d,K,hi):return None
    while lo<hi:
        mid=(lo+hi)//2
        if test(d,K,mid):hi=mid
        else:lo=mid+1
    return lo

if __name__=='__main__':
 for d in range(4,31):
    k0=(d-2)//2;old=interval(d,k0)[0];k=d//2; k1=k+1
    print(d, 'a',2*d+2,'prior tail',old,'K=floor(d/2)',interval(d,k),start(d,k),'K=floor(d/2)+1',interval(d,k1),start(d,k1),'higher',[(K,start(d,K)) for K in range(k1+1,d+1) if start(d,K)!=None])
 count=0;extra=0; high=0;whole=0
 for d in range(4,501):
    for K in range(1,d+1):
      lo,hi=interval(d,K); z=start(d,K)
      if z is None: continue
      count+=1
      assert test(d,K,z)
      if z>max(lo,2*(d+1)):assert not test(d,K,z-1)
      assert r(2*d+2,z)==(d+1)*(z-d)+K
      if K>(d-2)//2:
       assert hi is not None
       extra+=hi-z+1
       if K>d//2:high+=hi-z+1
       whole+=z==lo
 print('d=4..500 nonempty intervals',count,'additional widths vs earlier small-K theorem',extra,'of which 2K>d',high,'entire new intervals',whole)

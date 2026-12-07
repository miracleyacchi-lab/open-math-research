from dynamic import *

def family(t):
 assert t>=4
 s=4*t*t;d=s-1;a=2*s;m=(2*t-1)*(6*t-5);r=t*t*(6*t-5)**2
 h=3*t*t-t-1;k=t*t;W=9*t*t-15*t+6;e=t*t+t;A=3*t*t-4*t+1
 assert parameters(d,m)==(s,r,h,k,W,e,A)
 assert r*(m+d)==s*m*m and m>=a and m<(a-1)*(m-1)
 assert 0<k<=h<=d and h-1-A==3*(t-1)>0 and e*W>=A
 p=setup(d,m,3);assert p is not None
 *_,q,L,rem,U=p
 assert rem==0 and L>=1 and U>=2*A
 assert q*6==W and 3*(A//6)>=q
 # first k core owners get no head-label tokens; all groups still active.
 # Remaining 3k pairs share qk tokens equally.
 lo,extra=divmod(q,3)
 assert cd(q,3)<=A//6 and cd(q,3)<=q*L
 assert gcd(r,a)==t*t and gcd(r,m)==6*t-5
 # evaluate cap without constructing huge arrays at large t
 cap=2*((s-k)*A-W*k);assert cap==6*t*t*(t-1)
 G=divisor(d,m)
 if t%5:assert G==t*t*(6*t-5) and G-cap==t*t
 return a,m,r,cap,G
for t in range(4,10004):family(t)
print('FAMILY_ARITHMETIC_PASS',10000, 't=4..10003',flush=True)
for t in [4,5,6,7,8,9,10,11,20,101,1001]:print('FAMILY',t,*family(t))
# literal schedules for bounded t only
for t in range(4,16):
 a,m,r,cap,G=family(t);d=a//2-1;s,r,h,k,W,e,A=parameters(d,m);q=W//6
 l,x=divmod(q*k,s-k);T=[0]*k+[l]*(s-k-x)+[l+1]*x;Z=[1]*k+[0]*(s-k)
 assert residual(setup(d,m,3),3,T,Z)==cap
 # schedules can be big; check priority implementation at first t
 if t==4:
  h,k,marks,blocks,core=schedule(d,m,3,T,Z);P,Q=priorities(k,blocks,core)
print('FAMILY_SMALL_SCHEDULE_PASS',12)

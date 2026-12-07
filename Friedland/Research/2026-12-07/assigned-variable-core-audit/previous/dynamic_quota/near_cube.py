"""Uniform exact mixed-width schedule for perfect (6t+2,6t+3,6t+3)."""
from dynamic import *
from mixed import coin_plan

def near(t):
 assert t>=5 and t!=6
 s=3*t+1;d=3*t;m=6*t+3;r=3*(2*t+1)**2;h=k=2*t+1;W=4*t+2;e=t-1;A=W
 assert parameters(d,m)==(s,r,h,k,W,e,A)
 assert r*(m+d)==s*m*m
 L=(t+2)//2;U=h*h-k
 assert U>=2*(h-1)
 D=[t+1]*k+[2*t+1]*t
 if t%2:
  q3=1;q2=t-1
  Y=[2]*((t+1)//2)+[0]*(k-(t+1)//2)+[1]*t
 else:
  assert t>=8;q3=3;q2=t-4
  Y=[3]*((3*t+2)//2)+[1]*(k-(3*t+2)//2)+[1]*t
 X=[(v-3*y)//2 for v,y in zip(D,Y)]
 assert all(2*x+3*y==v and 0<=x<=q2*L and 0<=y<=q3*L for x,y,v in zip(X,Y,D))
 assert sum(X)==q2*k and sum(Y)==q3*k and 4*q2+6*q3==W
 assert coin_plan(D,k,L,q2,q3) is not None
 return s,m,r,h,k,W,e,q2,q3,X,Y

if __name__=='__main__':
 # huge t tested by analytic checks on compressed classes below; use explicit arrays on small values.
 for t in range(5,301):
  if t!=6:near(t)
 for t in range(7,10007):
  k=2*t+1;s=3*t+1;W=4*t+2;L=(t+2)//2
  q3=1 if t%2 else 3;q2=(W-6*q3)//4
  cls=[((t+1)//2,t+1,2),(k-(t+1)//2,t+1,0),(t,2*t+1,1)] if t%2 else [((3*t+2)//2,t+1,3),(k-(3*t+2)//2,t+1,1),(t,2*t+1,1)]
  assert sum(n for n,v,y in cls)==s
  assert all(n>=0 and (v-3*y)%2==0 and 0<=(v-3*y)//2<=q2*L and 0<=y<=q3*L for n,v,y in cls)
  assert sum(n*(v-3*y)//2 for n,v,y in cls)==q2*k and sum(n*y for n,v,y in cls)==q3*k
  assert 4*q2+6*q3==W
 print('NEAR_CUBE_ARITHMETIC_PASS',295,10000,flush=True)
 for t in (5,7,8,11,100):
  s,m,r,h,k,W,e,q2,q3,X,Y=near(t);print('NEAR',t,2*s,m,r,'q2,q3',q2,q3,flush=True)

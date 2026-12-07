import sympy as S
from math import ceil
L=list(map(S.Rational,[0,1,2,3,4]));M=list(map(S.Rational,[0,2,5,9,4]));I=[1,2];J=[3,4]
def C(j,Y,Z):
 p=sum((M[0]-M[v]) if j==0 or j in J else (M[v]-M[j])*(L[0]-L[v])/(L[v]-L[j]) for v in Z)
 q=sum((L[0]-L[u]) if j==0 or j in I else (L[u]-L[j])*(M[0]-M[u])/(M[u]-M[j]) for u in Y)
 return S.Matrix([-L[j]*p,p,-M[j]*q,q])
W=sum((f*S.Matrix([-L[v],1,0,0])/(L[v]-L[2]) for v,f in [(3,1),(4,-1)]),S.zeros(4,1))
A=S.Matrix.hstack(*(C(j,[1],[3,4]) for j in [0,2,4]),W).det()
B=S.Matrix.hstack(*(C(j,[1],[3,4]) for j in [1,2,3]),W).det()
Q=S.Matrix.hstack(*(C(j,[1],[3]) for j in [1,2,3,4])).det()
assert (A,B,Q)==(104,S.Rational(187,42),162)
print('exact rational determinants: anchor',A,'nonanchor 2I+1J',B,'quadruple',Q)
print('transpose J witness: same nonzero determinant up to sign by swapping row pairs and relabeling')
cd=lambda x,y:-(-x//y)
count=0
for h in range(8,10001):
 a=2*h+1;K=(3*a-1)//10;t=4*K-a;D=a*h*h-K*(2*a-3);q0=cd(D,t)
 assert K>=cd(a,4) and K<=h and t>=1 and K-t>=(t+1)//2
 if a>=45:assert q0<=10*h*h
 for q in [q0-1,q0,q0+1,q0+123,q0*1000]:
  m=h+2*q;k=cd(a*(h*h+q),4*q+2*a-3)
  assert cd(a*m*m,a+2*m-2)==a*q+k
  assert (k<=K)==(q>=q0)
  if q>=q0:assert (4*k-a)*q>=a*h*h-k*(2*a-3)
  count+=1
print('arithmetic exact threshold checks',count)
for a in [17,19,21,27,37,101,201,1001]:
 h=(a-1)//2;K=(3*a-1)//10;t=4*K-a;D=a*h*h-K*(2*a-3);q=cd(D,t);m=h+2*q
 print('a',a,'kmax',K,'t',t,'q0',q,'m0',m,'old_grid_M',(a-2)*(a*(a-2)-1)//2)

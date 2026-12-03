"""Independent exact check of the odd-L central block, including scale exponents."""
from audit import roots, cross
from fractions import Fraction
from itertools import combinations
from math import prod

def det_bareiss(A):
 A=[list(map(int,row)) for row in A];n=len(A);sign=1;d=1
 for k in range(n-1):
  j=next((j for j in range(k,n) if A[j][k]),None)
  if j is None:return 0
  if j!=k:A[k],A[j]=A[j],A[k];sign=-sign
  pivot=A[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    x=A[i][j]*pivot-A[i][k]*A[k][j];assert x%d==0;A[i][j]=x//d
  for i in range(k+1,n):A[i][k]=0
  d=pivot
 return sign*A[-1][-1] if n else 1

for a,b,L,delta in [(6,8,3,16),(7,7,3,18),(7,11,3,24),(9,12,5,47),(11,14,7,80),(12,20,7,104)]:
 h=a+b-2;u=(L-1)//2;M=h-2*(L+1);d=delta-L*(L+1);ell=d-u*M;s=L+2
 if not(ell>0 and 2*ell<=M and s<=a):continue
 A=L;B=L+1;central=u
 lo=set(range(u))|{A};hi=set(range(u+1,L))|{B};
 def sc(i):return 1 if i in lo else -1 if i in hi else 0
 def ext(i):return roots(a,b,i)-set().union(*(cross(i,j) for j in range(s) if i!=j))
 for i in range(s):
  E=ext(i);assert len(E)==M
  assert {sc(p)+sc(q) for p,q in E}=={sc(i)}
 exps=list(range(ell))+list(range((u+1)*M,(u+1)*M+ell));assert len(set(exps))==2*ell
 # Distinct positive integer nodes, generated from actual central products.
 # Bareiss determinant on the selected square limit matrix, no floats.
 xs=[2**(p+a*q) for p,q in sorted(ext(central))][:2*ell]
 mat=[[x**j for j in exps] for x in xs];det=det_bareiss(mat);assert det!=0
 print('ODD_CENTRAL',a,b,L,delta,'M',M,'ell',ell,'det_bit_length',abs(det).bit_length(),'mod1009',det%1009,flush=True)

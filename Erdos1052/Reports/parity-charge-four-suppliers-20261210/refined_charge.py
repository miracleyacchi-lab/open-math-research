from fractions import Fraction as F
from math import isqrt
from pure_target import check as residual
import json
PS=tuple(p for p in range(3,1000,2) if all(p%d for d in range(2,isqrt(p)+1)))
def possible(p):return all(p==q or p%q for q in PS)
def leaf(W,K=8,J=24):
 z=F(0);ret=0;C=1/(1-F(1,5**W))
 for w in range(W,W+K):
  h0=1+w%2
  for j in range(J):
   h=h0+2*j;p=2**h*5**w-1
   if possible(p):z+=F(2,p-1);ret+=1
  z+=2*C*F(1,2**(h0+2*J)*5**w)*F(4,3)
 w=W+K;c=F(2,3) if w%2==0 else F(1,3)
 z+=2*C*F(1,5**w)*(c+(1-c)/5)/F(24,25)
 return z,ret
def alt_leaf(W,K=8,J=24):
 s=F(0);ret=0
 for hpar in (0,1):
  w0=W+int((W+hpar)%2!=1);h0=1 if hpar else 2
  for w in range(w0,W+K,2):
   for h in range(h0,h0+2*J,2):
    p=2**h*5**w-1
    if not any(p%q==0 and p!=q for q in PS):s+=F(2,p-1);ret+=1
   s+=F(8*5**W,3*(5**W-1)*2**(h0+2*J)*5**w)
  w1=w0+K
  s+=F(8*25*5**W,3*24*(5**W-1)*2**h0*5**w1)
 return s,ret
def verify():
 out=[]
 for W,k,bits,e0,a0 in [(16,0,35,41,39),(19,1,43,41,46),(27,2,61,55,63)]:
  l,n=leaf(W);assert (l,n)==alt_leaf(W)
  c=F(5,6) if W%2==0 else F(7,12)
  exact_z=l+c/(5**W-1);z=(F(15,8) if W==16 else F(7,10))/(5**W-1);assert exact_z<z;A=1+F(1,5**e0);lam=2-F(1,2**bits)
  assert z<1 and lam*A/(1-z)<F(2**(a0+1),2**a0+1)
  assert e0-2>k*(W-1)
  Q=2*5**W-1;assert Q>2**22+1
  for X,Y in [(1,2),(2,4)]:
   b=F(4,3) if Y==2 else F(12,11)*F(14,13)*F(18,17)
   assert b*F(Q+1,Q)*A<F(2**(Y+1),5**X)
  res=[]
  if k==2:
   fac=A/(1-z)
   res=[residual(3,6,{3,7,11,13,19,37,109,5},fac),residual(4,9,{7,19,151,199,397,2113,5},fac)]
   assert all(not r['survivors'] for r in res)
  out.append({'W':W,'retained_charge_cap':k,'gap_bits':bits,'e0':e0,'a0':a0,'leaf_candidates':n,'scaled_leaf_upper':str(F((l*(5**W-1)*1000000).__ceil__(),1000000)), 'deleted_mass_upper':str(z),'pure_residual':res})
 assert 2+15+18+26==61
 D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
 allowed=[e for e in range(41,62) if (e%2==0 or e%6==1) and e%8 and all(e%(2*d)!=d for d in D) and all(e%q for q in (11497,18013,11071))]
 assert allowed==[43,44,46,52,58,61]
 return {'bounds':out,'max_e_with_three_suppliers':61,'remaining_literal_small_e':allowed}
if __name__=='__main__':print(json.dumps(verify(),sort_keys=True))

"""Integer checks of the uniform group formulas, not generic rank tests."""
from collections import Counter
from verify import exp,groups,qraw
out=Counter(); maxratio=(0,None); examples=[]
for a in range(3,21):
 for b in range(a,41):
  for c in range(b,(a-1)*(b-1)+1):
   r=exp(a,b,c);M=groups(r,c);s=a+b-2;d=a*b-r;sig=r*s-c*d
   assert d>=s and all(0<=m<=min(a,b) for m in M)
   Q=[qraw(a,b,r,m) for m in M];delta=sum(max(0,q) for q in Q);G=sum(m*(m-1) for m in M);over=sum(max(0,-q) for q in Q)
   assert G+over==delta+sig
   out['formats']+=1;out['gauge_only_budget_impossible']+=int(G<delta);out['initial_full']+=int(delta==0);out['nonmultiple_all_three']+=int(r%a!=0 and r%b!=0 and r%c!=0)
   out['acyclic_donor_sink_budget_impossible']+=int(sum((m*(m-1)+max(0,-q)) for m,q in zip(M,Q) if q<=0)<delta)
   if delta/(a*b*c)>maxratio[0]:maxratio=(delta/(a*b*c),(a,b,c,r,delta))
print(dict(out));print('max_initial_corank_fraction_in_scan',maxratio)
# Arithmetic for the infinite obstruction family; proof is symbolic in THEOREM.
for h in range(2,101):
 for b in [max(2*h,2*(h-1)**2+1,h*(h-1)+1),10**6+3,10**9+7]:
  c=b+2*h-2;r=h*b;assert exp(2*h,b,c)==r
  m,t=divmod(r,c);assert m==h-1 and t==b-2*(h-1)**2
  assert qraw(2*h,b,r,h)==-h*(h-1)
  assert qraw(2*h,b,r,h-1)==b-h*(h-1)
  assert r*(2*h+b+c-2)==2*h*b*c
print('infinite_family_symbolic_formula_regression',99*3)

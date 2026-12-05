from functools import lru_cache
from itertools import product
from math import prod,gcd
from fractions import Fraction
import json
import sympy as s
from pathlib import Path
exec(Path(__file__).with_name('audit.py').read_text().split('stats=dict')[0])
stats=dict(scales=0,budget_states=0,exact_DP_agreement=0,loss_certificates=0,loss_certificates_pass=0,independent_only_states=0)
@lru_cache(None)
def best_value(t,b,L,B):
 p,h,w,ch=t;x=b**L;H=height(t);M=b**h*(7-b)**w;k=max(0,(H-B+L-1)//L)
 # knapsack max product, using only feasible child budgets
 dp={0:1}
 for c in ch:
  nd={}
  for used,val in dp.items():
   for bc in range(min(height(c),B-used)+1):
    v=best_value(c,b,L,bc)
    if v is not None:nd[used+bc]=max(nd.get(used+bc,0),val*v)
  dp=nd
 if not dp:return None
 v=M*max(dp.values())-x**k
 return v if v>0 else None
# Enumerate cut-budget allocations from actual arbitrary assignments and check a general loss certificate.
def marking(t,b,L,kseq):
 p,h,w,ch=t;k=next(kseq);cc=[marking(c,b,L,kseq) for c in ch];x=b**L
 val=b**h*(7-b)**w*prod(c[0] for c in cc)-x**k
 ok=val>0 and all(c[1] for c in cc)
 loss=Fraction(x**k-1,p)+sum((c[2] for c in cc),Fraction(0))
 return val,ok,loss
for b in (2,5):
 for p0 in s.primerange(3,1100):
  p=int(p0)
  if p in (2,5):continue
  o=int(s.n_order(b,p))
  if o%2 or o>140:continue
  try:t=tree(p,b)
  except ValueError:continue
  ps=[v[0] for v in nodes(t)]
  if len(ps)!=len(set(ps)) or prod(v+1 for v in ps)>=2*prod(ps):continue
  n=o//2;H=height(t)
  for L in map(int,s.divisors(n)):
   S=states(t,b,L);stats['scales']+=1
   for B in range(H+1):
    exp=max((u[1] for u in S if u[2]<=B),default=None)
    assert best_value(t,b,L,B)==exp
    stats['budget_states']+=1;stats['exact_DP_agreement']+=1
   ns=list(nodes(t))
   # Includes deliberately infeasible assignments; bounded small fixtures only.
   for ks in product(range(3),repeat=len(ns)):
    val,ok,loss=marking(t,b,L,iter(ks));stats['loss_certificates']+=1
    if loss<=Fraction(1,2):assert ok;stats['loss_certificates_pass']+=1
   stats['independent_only_states']+=sum(not u[-1] for u in S)
# Exact strict improvement beyond all old admissible assignments for one extra fixture.
b=2;p=2053;n=1026;L=3;x=8;q=n//L;t=tree(p,b);H=height(t);o=int(s.n_order(b,p));assert o==2*n
m=o//gcd(o,L);V,B=cyc(b,L,m);d=V.degree();assert V.eval(1)%p==0
S=states(t,b,L)
def score(st):
 k,val,D,K,C,P,old=st;return Fraction(C**d*B**P.degree(),b**(d*(H-D)))
old=min((u for u in S if u[-1]),key=score);new=min(S,key=score)
assert score(new)<score(old) and not new[-1]
assert score(old)==65**216*25**2 and score(new)==35**216*25**3
for st in S:
 k,val,D,K,C,P,oldflag=st;R=abs(int(s.resultant(V,P)));v=b**(d*(H-D));assert R>0 and R%v==0 and R//v%p==0 and R<=C**d*B**P.degree()
result=dict(stats=stats,strict_fixture=dict(p=p,n=n,q=q,L=L,m=m,d=d,B=B,all_states=len(S),old_states=sum(u[-1] for u in S),old_D=old[2],new_D=new[2],old_K=old[3],new_K=new[3],old_poly=str(old[5].as_expr()),new_poly=str(new[5].as_expr()),old_bound='65^216 * 25^2',new_bound='35^216 * 25^3'))
print(json.dumps(result,indent=2,sort_keys=True))

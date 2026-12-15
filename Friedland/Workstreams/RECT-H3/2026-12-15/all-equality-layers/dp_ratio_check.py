from prior_check import dp_cost
from fractions import Fraction
from functools import lru_cache
count=0
for t in range(2,11):
 for mask in range(1<<(t-1)):
  I=tuple(i for i in range(t-1) if mask>>i&1)
  e=sum(2*(t-1-i) for i in I)
  for r in range(1,2*t+2):
   delta=max(0,2*t-r)**2//4
   assert (dp_cost(t,r,I)-t)*t*(t-1)>=(t*(t-1)-delta)*e
   count+=1
print('proportional bound exhaustive masks/ranks',count)
# check stronger minimization identity via independent scalar-rank DP at breakpoint
count=0
for T in range(2,31):
 for r in range(1,2*T+2):
  den=T*(T-1);num=2*(den-max(0,2*T-r)**2//4)
  d={(0,k):0 for k in range(r+1)}
  for m in range(1,T+1):
   for k in range(r+1):
    vals=[int(k>0)*den+d[m-1,k],2*k*den-num*(m-1)+d[m-1,k]]
    if k:vals.append(k*den+(den-num)*(m-1)+d[m-1,k-1])
    if k>=2:vals.append(den+(2*den-num)*(m-1)+d[m-1,k-2])
    d[m,k]=min(vals)
    full=(m*m-max(0,2*m-k)**2//4)*den-num*m*(m-1)//2
    assert d[m,k]==min((m if k else 0)*den,full)
    count+=1
print('strong minimum identity recurrence states',count)

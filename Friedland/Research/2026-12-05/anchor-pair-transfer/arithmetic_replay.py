# Arithmetic-only replay; the full geometry replay is in the local ZIP recorded in AUDIT.md.
from collections import Counter
stats=Counter()
for D in range(5,31):
 for e in range(D,51):
  S=D+e-2
  for a in range(e,(D-1)*(e-1)+1):
   s=(a*D*e+S+a-1)//(S+a);h=s-a;eta=D*e-s-S;u=s-2*h
   stats['tested']+=1
   if h<2 or u<0 or eta<1:continue
   if u==0:stats['pair_only']+=1
   if u>0 and eta<=S-2 and u*((eta+1)//2)<=h:
    stats['extra_anchor']+=1
    stats['nonperfect']+=s*(S+a)!=a*D*e
    stats['odd_s']+=s%2
print(stats)
assert stats==Counter(tested=407407,pair_only=874,extra_anchor=2822,nonperfect=2813,odd_s=947)

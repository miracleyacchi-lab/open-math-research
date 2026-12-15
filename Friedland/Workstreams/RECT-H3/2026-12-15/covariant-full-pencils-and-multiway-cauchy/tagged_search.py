from gates import *
from collections import Counter
co=Counter();best={}
for A in range(6,122,2):
 for B in range(5,81):
  for C in range(A+B-1,min((A-1)*(B-1),5*A)):
   z=tagged(A,B,C)
   if not z:continue
   co['tagged']+=1
   if not multi(A,B,C) and not star(A,B,C):
    co['outside old and projected']+=1
    key=z[-5];best[key]=min(best.get(key,(10**100,)),(A*B*C,A,B,C,z))
print(co,flush=True);print(sorted(best.items()),flush=True)

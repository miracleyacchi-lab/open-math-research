import json
from collections import Counter
def geom(a,b,L,d):
 for j in (1,2,3):
  A=a-j;B=b-j;D=(3-j)*(L-3-j+1)+d
  for r in range(2,min(A,6)):
   if ((A-r)*(B-r)-1)*6 < (D+12)*((6-r)**2//4):return False
 return True

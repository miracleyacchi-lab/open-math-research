"""Exact finite complement to the proved unbounded tails."""
import json
tail={5:15,6:10,7:12,8:10,9:10}
cases=[]
for a,U in tail.items():
 for b in range(a,U):
  L=a+b-2;E=2*L+1;r=a*b-E
  for c in range(b+1,(a-1)*(b-1)):
   if not ((r-1)*L<c*(E+1) and c*E<=r*L):continue
   K=r-2*c;P=c-K
   assert K>0
   k=(P+K-1)//K
   if b<8 or L<13 or (a-3)*(b-3)<2*k+3 or (a-2)*(b-5)<2*k:
    cases.append([a,b,c])
expected=[[5,10,11],[5,12,14],[5,14,17],[6,6,7],[6,7,9],[6,8,11],[6,9,13],[7,7,11]]
assert cases==expected
print(json.dumps(cases))

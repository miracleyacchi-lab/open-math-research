import sys
from collections import Counter
def keys():
 for a in range(13,25):
  for b in range(a,35):
   l=a+b-2
   for c in range(2*l-5,(a-1)*(b-1)):
    e=a*b*l//(l+c)
    if e<=3*b:break
    r=a*b-e
    yield a,b,c,r,e,r*l-e*c,r*l//e
def easy(a,b,c,r):
 return b*c<=r+(r//a)*(b+c-2) or a*c<=r+(r//b)*(a+c-2) or a*b<=r+min(a//2,r//c)*(a+b-2)

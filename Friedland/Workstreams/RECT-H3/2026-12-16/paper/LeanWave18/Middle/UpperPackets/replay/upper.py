from scan import matching,zero
from collections import Counter
def label(a,b,c):
 l=a+b-2
 r=(a*b*c+l+c-1)//(l+c)
 if not r%a or not r%b:return 'div'
 if any(matching(x,y,z,r) for x,y,z in [(a,b,c),(b,a,c),(c,a,b)]):return 'matching'
 if any(zero(x,y,z,r) for x,y,z in [(a,b,c),(b,a,c),(c,a,b),(a,c,b),(b,c,a),(c,b,a)]):return 'zero'
 if b*c<=r+(r//a)*(b+c-2) or a*c<=r+(r//b)*(a+c-2):return 'spare'
 return 'outside'
if __name__=='__main__':
 for a in range(13,25):
  for b in range(a,65):
   l=a+b-2
   for c in range(2*l-5,(a-1)*(b-1)):
    e=a*b*l//(l+c)
    if e<=3*b:break
    if c==(a*b-e)*l//e and label(a,b,c)=='outside': print(a,b,c)

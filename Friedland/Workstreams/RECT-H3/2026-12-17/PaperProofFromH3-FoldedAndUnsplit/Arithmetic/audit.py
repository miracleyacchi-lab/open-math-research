from fractions import Fraction as F
from math import ceil
for l,r,a,k in [('1.25','2',26,7),('2','4',26,6),('4','5',26,7),('5','6',26,8),('6','6.75',26,9),('6.75','7',27,9)]:
 l,r=F(l),F(r);b=a*a;W=a+k-3
 chi=r*(1+F(a-2,b))+F(1,b)
 u=min(F('.54'),chi/(a-2*chi))
 h=ceil(r*(1+F(a-2,b)))
 c0=max(x+x*(1+u)/(x-1) for x in [l,r])
 cs=max(c0,(2+u)*(1+u)+2) if l==2 else c0
 cb=F(b-k+1,b-2*k+2)*(c0+(r-1)*W/((1+1/u)*b-W))
 margin=(a-k)*(1-F(k*(h+1)+h,b))-h*(k-1-l)
 assert k>=h+1 and b>=k*(h+1) and cs<k and cb<k and margin>0
 print(l,r,a,k,h,*[f'{float(x):.8f}' for x in (u,cs,cb,margin)])

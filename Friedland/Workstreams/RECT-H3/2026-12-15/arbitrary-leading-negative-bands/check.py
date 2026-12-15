from math import gcd
count=0
for Y in range(6,46):
 for n in [Y+1,2*Y+1,5*Y+1]:
  for j in range(1,16):
   lam=(100+j)*Y+2
   a=lam*n+1
   b=lam*(lam*n*n-n+Y)
   L=a+b-2
   c=(lam-1)*L
   E=n*L+Y
   r=a*b-E
   q=L%Y
   K=r-n*c
   P=c-K
   h=(L-Y-q)//Y
   spill=P-K*h
   assert 4<=a<=b<c<(a-1)*(b-1) and r*L==c*E and q==3
   assert a>=6*n*Y+3 and b>=100*n*Y**3 and L>=n*(n+1)+2*Y
   assert K>=4*Y and P>=2*K and h>=2 and spill*Y==K*q
   step=q//gcd(q,Y)
   full,left=divmod(spill,step)
   assert full*(Y//gcd(q,Y))+(left*Y+q-1)//q==K
   f=2*n*L+(n+1)*Y**2+2*n*n*Y
   assert (a-n*Y-1)*(b-n*Y-1)>f
   count+=1
print(count,'exact integer controls; no tangent matrix ranks inferred from this run.')

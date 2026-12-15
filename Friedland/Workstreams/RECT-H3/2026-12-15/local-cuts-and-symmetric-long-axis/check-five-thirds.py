#!/usr/bin/env python3
"""Exact scalar endpoint checks. Does not calculate a tensor Jacobian."""
from fractions import Fraction as F
from math import floor
q=lambda s:F(str(s))
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
ck(q(.611)-q(.606)-q(.611)*q(.606)/100>q(.00051))
ck((1+q(.846)/100)*(1-q(.232)/100)>=1+q(.611)/100)
ck((1+q(.915)/230)*(1-q(.302)/230)>=1+q(.611)/230)
ck(q(.999)*100/101-q(.846)>q(.143))
ck(q(.999)*230/231-q(.915)>q(.079))
ck((1+q(.611)/100)/(1-F(2,100000))/101<q(.011))
for X,e,loss in [(100,q(10.3),q(.00612)),(230,q(17.1),q(.00271))]:
 ck(q(.498)*(q(.999)-2*(e+1)/X)>loss*(e+1)+e*e/(4*X))
for X in [100,230]:
 ck(1/(1+q(.606)/X)-F(1,1000*X)>q(.9939 if X==100 else .9973))
ck(q(.999)**2/2-F(1,2000)-q(.007)**2/2>q(.498))
ck(q(.14)*q(7.2)>1+q(.611)/100)
ck(q(.079)*q(12.72)>1+q(.611)/230)
ck(q(7.2)*q(.6)+F(1,1000)<q(.989)*q(4.55))
ck(q(12.72)*q(.6)+F(1,1000)<q(.989)*q(7.78))
x0=q(.14)*q(1.01)+q(7.2)*q(.6)+F(2,1000)
x1=q(.079)*(1+F(1,230))+q(12.72)*q(.6)+F(2,1000)
ck(x0<=q(4.4634) and (1-q(1.212)/100)*(q(4.6)-F(1,1000))>x0)
ck(x1<q(7.714) and (1-q(1.212)/230)*(q(7.8)-F(1,1000))>x1)
ck(q(.4542)*q(10.1)>q(1.00611)*q(4.55))
ck(q(.466)*q(16.8)>q(1.002657)*q(7.78))
ck(32*q(1.00611)*q(.6)/100+q(10.1)/20+F(1,1000)+q(.144)<1)
ck(32*q(1.002657)*q(.6)/230+q(16.8)/34+F(1,1000)+q(.245)<1)
ck(q(10.1)+q(.144)<q(10.3) and q(16.8)+q(.245)<q(17.1))
ck(125*147*146>q(.82)*148**3)
ck(q(.82)*q(2.5)**2>q(1.01)*q(1.68)**3)
ck(q(2.5)*100/q(1.68)>148)
print(f"PASS: {checks} exact rational endpoint inequalities.")

for X in [100,101,145,175,229,230,231,321,500]:
 for a in sorted({max(1000,2*X),max(1000,4*X),max(1000,2*X**2),max(1000,(5*X**2+1)//2)}):
  b=X*a; L=a+b-2; N=a*b
  for c in {max(b+1,(5*b*b+3*a-1)//(3*a)),N//2-L+1,L, (a-1)*(b-1)-1}:
   if not b<c<(a-1)*(b-1):continue
   r=(N*c+L+c-1)//(L+c);E=N-r
   if 3*a*c<5*b*b or E<2*L:continue
   v=F(E,b-1); e0=int(a/v);t0=int(e0*v)
   ck(t0<=a and e0>0 and t0*(b-1)<=e0*E)
   ck(1-F(t0,e0)/v<1/(a-v))
   ck(1/(a-v) <= (q(.232) if X<230 else q(.302))/X)
print("PASS: supplementary exact format-level interpolation comparisons.")

#!/usr/bin/env python3
from fractions import Fraction as F
A=F(1000)
assert (A-6)/4*F('.927')*F('.113')/(1+F('.113'))>F('23.3')
assert 1/(1-F('2.26')/(F('.998')*F('23.3')))<F('1.11')
assert (1+F('.5')/F('.998'))*(1+F('.5'))<F('2.26')
low=[
 ('1.5','2','9.6','.0023',330,3,'1.02'),
 ('2','4','6','.005',199,5,'1.031'),
 ('4','15','6','.019',54,18,'1.45')]
for i,(p,q,x,et,k,c,m) in enumerate(low,1):
 p,q,x,et,m=map(F,(p,q,x,et,m))
 xi=q*(1+1/x)/A+1/(A*A*x)
 assert xi/(1-2*xi)<et
 assert q*(1+1/x)<=c and (k+1)*c<=A
 f=lambda t:(1+et)*t/(k*(1-1/((1-et)*t)))
 assert max(f(p),f(q))<1-1/m
 print('low row',i,'M/m upper',max(f(p),f(q)))
rows=[
 ('15','.03','5.999',50,'1.038','.80','.35'),
 ('30','.06','5.999',25,'1.082','.90','.35'),
 ('60','.15','123',12,'1.22','.95','1'),
 ('150','.30','2780',6,'1.006','.98','2.3')]
for i,(q,rr,x,k,C,beta,u) in enumerate(rows,1):
 q,rr,x,C,beta,u=map(F,(q,rr,x,C,beta,u))
 v=(k-4)*u
 assert k*rr*(1+1/x)/2+51/A<1
 assert (1+F(4,k))*(1+1/x)/2+2/q<2-C
 assert beta<=1-3/q
 if i<=3:
   xi=rr*(1+1/x)+1/(A*A*x)
   assert xi/(1-2*xi)<C-1
 slope=beta*(F('1.5')-F(2,k))/2-C/2
 endpoint=(beta*x+F('.999'))*(F('1.5')-F(2,k))/2-C*(1+x/2)
 assert slope>0 and endpoint>0
 leading=beta*(k-2)*v-F('1.998')*k
 deriv=leading*x*x-F('3.996')*v*x-F('.999')*v*v
 assert leading>0 and deriv>0 and 2*leading*x>F('3.996')*v
 margin=u/2*(beta+F('.999')/x)*(k*x+v)/(2*x+v)-C*(1+u)
 assert margin>F('.05')
 print('pair row',i,'M/a=u0 endpoint margin',margin)
assert 1/((1+1/F(2780))*(F('.30')+1/(A*A*2780)))-2>F('1.32')
assert 1/(F('1.32')*150)+1/(F('1.32')*2779)<F('.006')
assert 1/(F('1.32')*2780)+1/(F('1.32')*150)<F('.006')

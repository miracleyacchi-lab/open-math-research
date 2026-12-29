"""Reproducible arithmetic diagnostics, separate from the Lean proofs.
No count here asserts membership in the original U2 domain. The original
geometric, nonhit and endpoint predicates are not all evaluated here.
The two examples at d=34 and three at d=54 have their own GridSpan proofs.
"""
from math import gcd
def cap(d,v):
 return max(v*(v-2+d)*d,(d-1+(d*(d-1)-1)//(v-2))*d)
def search(d,lo=25000):
 if d*d>lo:raise ValueError('search applies where d² ≤ b')
 for a in range(5,(d+2)//2+1):
  A=a*(a-2+d)
  upper=A*d-1
  if 2*a==d+2:upper=A*d//2
  for s in range(a-2,d-a+3):
   t=d-s
   if gcd(d,s)>1 or (d+7<=3*a and 2*s+2>d):continue
   if (s-1)%t+1<=a-3 or (t-1)%s==0:continue
   low=(lo+a-2+d-s+d-1)//d
   high=min((upper-s)//d,d-2+((d-2)*d+s-1)//(a-3))
   q=pow(s,-1,d)
   for m in range(low,high+1):
    e=d*m+s
    b=e-(a-2+d)
    assert b>=lo
    r=a*b-e
    c=r*(a+b-2)//e
    h=r-c
    assert e>(m+2-d)*(d+a-3)
    if e%a==0 or e%b==0: continue
    p=(e*q-1)//d
    if p<=b and p*h>=q*r:continue
    if any(min(b,e*k//d)*h>=k*r for k in range(1,d+1)):continue
    yield a,b,c,r,d,e,s,t,m,h,h*e-r*d,q
def newer(v):
 a,b,c,r,d,e,s,t,m,*_=v
 k,z=divmod(s-1,t)
 if k+t+z<=m and e<=(m+1-(t+z))*(d+a-3) and (k+2)*m+k+1<=b:return 'sender'
 p,rem=divmod(t-1,s)
 if s+rem<=m and e<=(m-(s+rem))*(d+a-3) and (p+2)*m+1<=b:return 'receiver'
 return 'open'

def details(w):
 a,b,c,r,d,e,s,t,m,*_=w
 print((a,b,c,r),'d,e,s,t,m:',(d,e,s,t,m),'rule:',newer(w))
 if e<=(m+2-d)*(d+a-3):print('The single-sender test also applies.')
 assert e==a*b-r and e==a+b-2+d
 assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
 assert 4<=a<=b<c<(a-1)*(b-1)
 assert c==r*(a+b-2)//e

if __name__=='__main__':
 from collections import Counter
 print('These are arithmetic filters. A retained row has not passed the full U2 definition.')
 for a,b,c,r in [(16,26045,390118,390627),(17,28254,451472,452015)]:
  e=a*b-r
  m,s=divmod(e,34)
  details((a,b,c,r,34,e,s,34-s,m))
  assert e<=(m+2-34)*(34+a-3)
 for d in range(52,65):
  rows=list(search(d))
  print('d',d, 'retained',len(rows),dict(Counter(map(newer,rows))))
  if d<=57: assert all(newer(w)!='open' for w in rows)
  if d==54:
   assert [w[1] for w in rows]==[25817,25837,25841]
   for w in rows: details(w)
  if d==58:
   keep=[w for w in rows if newer(w)=='open']
   assert [w[1] for w in keep]==[25482,25492]
   for w in keep: details(w)
 print('Check of slots and the rounded bound for d=24 and v=5')
 d,v=24,5
 n=(2*d-3)//3
 assert max(v*(v-2+d)*d,(n+1+((n+1)*d-1)//(v-2))*d)==3432

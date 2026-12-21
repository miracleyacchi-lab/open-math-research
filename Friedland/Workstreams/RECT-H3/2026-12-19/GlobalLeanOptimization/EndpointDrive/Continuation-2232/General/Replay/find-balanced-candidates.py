"""Candidate screening only; not a Lean Scope, proof, or exclusion count."""
import argparse
p=argparse.ArgumentParser()
p.add_argument('--fourth',action='store_true')
opts=p.parse_args()
def expected(a,b,c):
   return (a*b*c+a+b+c-3)//(a+b+c-2)
def pencil(a,b,c,r):
   if c%2:return False
   t=min(a,r//(c//2))
   return 3<=t and 2*a*b<=2*r+t*(a+b-2)
def matching(a,b,c,r):
   return a*b<=r+min(a//2,b//2,r//c)*(a+b-2)
def spare(a,b,c,r):
   return b*c<=r+(r//a)*(b+c-2)
out=0
for b in range(696,850):
 m=b//2
 for a in range(25,(b if opts.fourth else min(b,180))+1):
  L=a+b-2
  for t in (range(4,8) if opts.fourth else range(-4,8)):
   c=L+t;r=expected(a,b,c)
   if expected(a,b,c+1)==r:continue
   if t==3 and b>=6*a:continue
   if a*(7*b+9)>14*r or 4*r>=a*(2*b+3):continue
   if spare(a,b,c,r) or spare(b,a,c,r):continue
   if any(pencil(*x,r) or matching(*x,r) for x in [(a,b,c),(a,c,b),(b,c,a)]):continue
   sig=r*(L+c)-a*b*c
   M=[(g+1)*r//a-g*r//a for g in range(a)]
   K=[(g+1)*sig//a-g*sig//a for g in range(a)]
   def ok(g):
    o=M[g];p=M[g-1]
    x=(b-o)*max(0,c-o-p)-max(0,r-o-p)
    return m<=o<=m+2 and 24<=c-o-p and m-1<=b-o and m<=4*x and 2*(max(0,x)+K[g])<=5*m
   if all(ok(g) for g in range(a)):
    print(a,b,c,r,t,flush=True)
    out+=1
    if out>=20:raise SystemExit

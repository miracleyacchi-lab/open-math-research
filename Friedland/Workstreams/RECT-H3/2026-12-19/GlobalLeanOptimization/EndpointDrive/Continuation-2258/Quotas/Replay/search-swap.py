def R(a,b,c):
 l=a+b+c-2
 return (a*b*c+l-1)//l
def H(a,b,c,r):
 m=b//2
 if not(25<=a and 348<=m and a*(7*b+9)<=14*r and 4*r<a*(2*b+3)):return False
 sig=r*(a+b+c-2)-a*b*c
 M=[(g+1)*r//a-g*r//a for g in range(a)]
 S=[(g+1)*sig//a-g*sig//a for g in range(a)]
 def z(g):
  o,p=M[g],M[g-1]
  X=(b-o)*max(0,c-o-p)-max(0,r-o-p)
  return m<=o<=m+2 and 24<=c-o-p and m-1<=b-o and m<=4*X and 2*(max(0,X)+S[g])<=5*m
 return all(z(g) for g in range(a))
def pencil(a,b,c,r):
 if c%2:return False
 t=min(a,r//(c//2))
 return 3<=t and 2*a*b<=2*r+t*(a+b-2)
def matching(a,b,c,r):
 return a*b<=r+min(a//2,b//2,r//c)*(a+b-2)
def spare(a,b,c,r):
 return b*c<=r+(r//a)*(b+c-2)
if __name__=='__main__':
 f=0
 for a in range(696,710):
  for b in range(a+1,2*a):
   for t in range(4,11):
    c=a+b-2+t;r=R(a,b,c)
    if R(a,b,c+1)==r:continue
    if H(a,b,c,r):continue
    if any(pencil(*o,r) or matching(*o,r) for o in [(a,b,c),(a,c,b),(b,c,a)]):continue
    if spare(a,b,c,r) or spare(b,a,c,r):continue
    if H(b,a,c,r):
     print(a,b,c,r,t,flush=True)
     f+=1
     if f>=10:raise SystemExit

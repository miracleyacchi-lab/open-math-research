from runpy import run_path
globals().update({k:v for k,v in run_path(__file__.replace("search-padding","search-swap")).items() if not k.startswith("__")})
def check(a,b,c,r):
 m=b//2
 if not(25<=a and 348<=m and a*(7*b+9)<=14*r and 4*r<a*(2*b+3)):return
 sig=r*(a+b+c-2)-a*b*c
 M=[(g+1)*r//a-g*r//a for g in range(a)]
 X=[];U=5*m//2
 for g in range(a):
  o,p=M[g],M[g-1]; Z=(b-o)*max(0,c-o-p)-max(0,r-o-p)
  if not(m<=o<=m+2 and 24<=c-o-p and m-1<=b-o and m<=4*Z and Z<=U):return
  X.append(Z)
 S=[(g+1)*sig//a-g*sig//a for g in range(a)]
 if all(x+s<=U for x,s in zip(X,S)):return
 if sum(U-x for x in X)<sig:return
 shift=next((k for k in range(1,a) if all(x+S[(g+k)%a]<=U for g,x in enumerate(X))),None)
 return max(X),sig,shift
i=0
for b in range(696,825):
 for a in range(25,b+1):
  L=a+b-2
  for t in range(3,10):
   c=L+t;r=R(a,b,c)
   if R(a,b,c+1)==r or t==3 and b>=6*a:continue
   if any(pencil(*o,r) or matching(*o,r) for o in [(a,b,c),(a,c,b),(b,c,a)]):continue
   if spare(a,b,c,r) or spare(b,a,c,r):continue
   z=check(a,b,c,r)
   if z is not None:
    print(a,b,c,r,t,z,flush=True)
    i+=1
    if i>=12:raise SystemExit

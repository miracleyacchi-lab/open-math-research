from permute import *
for line in sys.stdin:
 a,b,c=map(int,line.split())
 r=(a*b*c+a+b+c-3)//(a+b+c-2)
 plan=None
 for rad,tol,depth,trans,n,lim in [(0,1,1,0,2,.04),(0,1,1,1,1,.04),(0,0,2,1,1,.04),(0,0,1,0,2,.035),(1,0,0,0,2,.03)]:
  x,y=(a,b) if trans==0 else (b,a)
  d=2*(r//x)-y
  if d>9 or (rad>0 and d>5):continue
  plan=propose(a,b,c,rad,tol,depth,trans,n,lim)
  if plan:break
 print(a,b,c,*(plan or [-1]),flush=True)

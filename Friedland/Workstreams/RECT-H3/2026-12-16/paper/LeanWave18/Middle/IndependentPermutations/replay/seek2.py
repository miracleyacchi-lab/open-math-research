from permute import *
for line in sys.stdin:
 a,b,c=map(int,line.split())
 plan=None
 for rad,tol,depth,trans,n,lim in [(0,0,1,0,1,.045),(0,1,1,1,1,.04),(0,3,1,0,1,.05),(0,0,2,0,2,.063),(0,2,2,0,2,.07)]:
  plan=propose(a,b,c,rad,tol,depth,trans,n,lim)
  if plan:break
 print(a,b,c,*(plan or [-1]),flush=True)

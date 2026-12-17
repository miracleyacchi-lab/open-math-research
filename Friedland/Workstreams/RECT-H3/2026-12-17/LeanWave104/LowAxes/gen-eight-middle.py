import sys,ast
from pathlib import Path
from functools import lru_cache

SHAPES=sys.argv[1:]
M={}
for s in SHAPES:
 f=Path('suffix-'+s+'.log')
 if f.exists():
  for l in f.read_text().splitlines():
   if l.startswith('('):
    k,v=map(ast.literal_eval,l.split(' = '))
    M.setdefault(k,v)
LEAFS={(2,2,3,0,3,3,0):'(Route.small inverse_check)',(1,1,1,0,0,0,1):'Route.arm',(1,1,1,0,0,1,1):'Route.two',(1,1,1,1,0,0,0):'Route.owner'}
def close(k):
 if k in LEAFS:return True
 return M.get(k,False)
nums=lambda t:' '.join(map(str,t))
def perm(s,pre,post):
 p=[*zip(pre[:3],pre[4:])];t=[*zip(post[:3],post[4:])]
 for i in range(3):
  j=p.index(t[i],i)
  while j>i:
   p[j],p[j-1]=p[j-1],p[j]
   s='(Route.'+('ab' if j==1 else 'bc')+' '+s+')';j-=1
 return s
names={};src='';stem="EightMiddleGapThreeRoutes104"
def leaf(k):
 global src
 if k in names:return names[k]
 h=close(k)
 if h is True:s=LEAFS[k]
 else:
  l,r,(p,c,u,x,y)=h;a,b,g=(k[i] for i in p);X,Y,z=(k[i+4] for i in p)
  v=k[3]-u;d=g-c
  q=perm(leaf(l),l,(a,b,c,u,x,y,z+v));w=perm(leaf(r),r,(a,b,d,v,X-x,Y-y,z+u))
  s=perm('(Route.split '+nums((a,b,c,d,u,v,x,X-x,y,Y-y,z))+' '+q+' '+w+')',(a,b,g,u+v,X,Y,z),k)
 n='part'+str(len(names));names[k]=n
 src+=f'private theorem {n} : Route {nums(k)} :=\n  {s}\n'
 return n
kept=[]
for s in SHAPES:
 a,b,c=map(int,s.split('-'));r=(a*b*c+a+b+c-3)//(a+b+c-2)
 k=(a,b,c,r,0,0,0)
 if close(k):
  n=leaf(k)
  src+=f'theorem route_{a}_{b}_{c} : Route {nums(k)} := {n}\n'
  kept.append(s)
 else:print('NO DERIV',s,flush=True)
print('kept',len(kept),'nodes',len(names),flush=True)
Path(stem+'.lean').write_text('import NineSplitRoute25\nnamespace RectangularH3.SplitRoute26\nopen SplitRoute25\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n'+src+'\nend RectangularH3.SplitRoute26\n')

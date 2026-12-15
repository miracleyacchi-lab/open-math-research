import numpy as np
from continued import reduce,p
def graph(a,b,c,r):
  d,h=divmod(2*r,a); m=a-h
  target=[]
  if b+c-2*d==a-1:
    lows=list(range(h,a)); I=list(range(m))
    js=lows[1:]+lows[:1] if m>=2 else [1]
    target=[(i,j,l) for i,j,l in zip(I,js,lows)]
  edges=[(i,j) for i,j,l in target]
  parts=[[i,l] for i,j,l in target]
  flat={v for vs in parts for v in vs}
  parts += [[i] for i in range(a) if i not in flat]
  need=[d+int(i<h) for i in range(a)]
  for i,j in edges:need[i]-=1;need[j]-=1
  lists=[[i for i in iset for k in range(need[i])] for iset in parts]
  while sum(map(len,lists)):
    x,y=sorted(range(len(lists)),key=lambda i:-len(lists[i]))[:2]
    assert lists[x] and lists[y]
    edges.append((lists[x].pop(),lists[y].pop()))
  return edges,target
def check(a,b,c,r,seed):
  rg=np.random.Generator(np.random.PCG64(seed))
  Y=rg.integers(0,p,(r,b)); Z=rg.integers(0,p,(r,c))
  U=rg.integers(0,p,(a,b)); V=rg.integers(0,p,(a,c))
  s=np.arange(1,1+a)**2; t=np.arange(2,2+a)**2
  W=b+c
  def inv(x):return pow(int(x%p),-1,p)
  edges,tar=graph(a,b,c,r)
  assert tar and len(edges)==r
  def mat(eta):
    rows=[]
    for h,(i,j) in enumerate(edges):
      X=[i,j]+([tar[h][2]] if h<len(tar) and eta else [])
      for side,D,M in ((0,s,Y),(1,t,Z)):
        for k in range(2):
          v=np.zeros(a*W,np.float64)
          for q in X:
            cut=q*W+(b if side else 0)
            v[cut:cut+M.shape[1]]=(1 if k else -D[q])*M[h]
          rows.append(v%p)
    for i in range(a):
      inds=[j for j in range(a) if j!=i]
      z=inds[-1]
      for j in inds[:-1]:
        v=np.zeros(a*W,np.float64)
        v[i*W:i*W+b]=(U[j]-U[i])*inv(t[j]-t[i])-(U[z]-U[i])*inv(t[z]-t[i])
        v[i*W+b:(i+1)*W]=(V[j]-V[i])*inv(s[j]-s[i])-(V[z]-V[i])*inv(s[z]-s[i])
        rows.append(v%p)
    return np.stack(rows)
  return a*W,len(tar),reduce(mat(0),False),reduce(mat(1),False)
for case in [(5,5,7,12),(6,7,10,20),(7,27,31,93),(8,32,33,119)]:
  for seed in range(1,10):
    n,l,q0,q1=check(*case,seed)
    if q0==n-l and q1==n:break
  assert q0==n-l and q1==n
  print(*case,'seed',seed,'strip_dimension',n,'low_rows',l,'base_rank',q0,'repair_rank',q1)

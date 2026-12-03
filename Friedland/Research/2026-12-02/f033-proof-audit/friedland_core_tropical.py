import numpy as np
from scipy.optimize import linear_sum_assignment

def tropical(n):
 m=n+1;R=(n-2)*(n+1);K=R+2
 E=[]
 for p in range(n):
  ec=sorted([i+m*j for j in range(m) for i in range(m) if i!=j and i!=p and j!=p]);assert len(ec)==K
  E.append({e:idx for idx,e in enumerate(ec)})
 weights=np.full((2*n,2*n),-10**12,dtype=np.int64)
 signs=np.zeros((2*n,2*n),dtype=np.int64)
 for p in range(n):
  ep=sorted(E[p]);base=sum((l+1)*ep[l] for l in range(R))
  for b in range(2):
   replacement=ep[R+b]
   for r in range(2*n):
    i=r if r<n else r-n
    cell=(i,m-1) if r<n else (m-1,i)
    idx=E[p].get(cell[0]+m*cell[1])
    if idx is None: continue
    if idx>=R:
     if idx==R+b:weights[r,2*p+b]=0;signs[r,2*p+b]=1
    else:
     ev=[*ep[:idx],*ep[idx+1:R],replacement]
     nxt=sum((l+1)*ev[l] for l in range(R))
     weights[r,2*p+b]=nxt-base
     signs[r,2*p+b]=(-1)**(R-idx)
 cost=weights.max()-weights
 row,col=linear_sum_assignment(cost)
 maxw=int(weights[row,col].sum())
 margins=[]
 for i,j in zip(row,col):
  alt=cost.copy();alt[i,j]=10**14
  rr,cc=linear_sum_assignment(alt)
  val=int(weights[rr,cc].sum());margins.append(maxw-val)
 print('n',n,'maxw',maxw,'unique',min(margins)>0,'min_margin',min(margins),'assignment',list(map(int,col)),flush=True)
 return weights,signs,tuple(col)
if __name__=='__main__':
 for n in range(3,19):
  tropical(n)

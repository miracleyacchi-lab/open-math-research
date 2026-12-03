import numpy as np
from base import rref,rank,null,matrix_data,reduced,direct,exp,groups,qraw

def test(sh,p,explicit=False,literal=False):
 a,b,c=sh;r=exp(*sh);D=a*b-r;s=a+b-2
 rng=np.random.default_rng(20261203+123*a+7*b+c+p+10000*explicit)
 M=groups(r,c);ids=np.split(np.arange(r),np.cumsum(M)[:-1]);q=lambda m:max(0,qraw(a,b,r,m))
 for trial in range(20):
  data=matrix_data(a,b,r,p,rng)
  if data is None:continue
  X,Y,V,U=data;W=[null(np.vstack([U[i] for i in I]),p) for I in ids]
  if all(w.shape[1]==q(m) for w,m in zip(W,M)):break
 else:raise RuntimeError('no generic sample')
 ds=[w.shape[1] for w in W];off=np.cumsum([0]+ds);delta=sum(ds);flags=[];target=[]
 large=[g for g,m in enumerate(M) if m==3];small=[g for g,m in enumerate(M) if m==2]
 if explicit:per=len(large)//len(small)
 for g,I in enumerate(ids):
  m=len(I);fs=[]
  for j in range(m):
   P=np.vstack([U[i] for i in I[j:]]);assert D-rank(P,p)==q(m-j)
   L=null(P.T,p).T;_,rows=rref(L[:,:s].T,p);L=L[rows,:]
   B=s+q(m-j)-q(m-j-1);assert len(L)==B
   full=np.zeros((B,m*s),dtype=np.int64);full[:,j*s:]=L;fs.append(full)
  F=np.vstack(fs);P=np.vstack([U[i] for i in I]);assert rank(F,p)==len(F)==len(P)-rank(P,p);assert not np.any(F@P%p)
  flags.append(fs)
  if explicit:
   if m==3:z=large.index(g);target.append([small[z//per],large[(z+1)%len(large)],-1])
   else:z=small.index(g);target.append([small[(z+1)%len(small)],-1])
  else:target.append([int(rng.choice([h for h in range(c) if h!=g])) for _ in range(m)])
 assert sum(sum(map(len,f)) for f in flags)-delta==r*s-c*D
 blocks=[[] for _ in range(c)];gauge=[[] for _ in range(c)];rows=[];count=0
 for g,I in enumerate(ids):
  for j,i in enumerate(I):
   F=flags[g][j];h=target[g][j]
   if not len(F):continue
   count+=1;E=F[:,j*s:(j+1)*s]@U[i]%p;assert h>=0 and h!=g
   Ni=null(U[i],p);WR=null(np.vstack([U[k] for k in I[j+1:]]),p) if j+1<len(I) else np.eye(D,dtype=np.int64)
   S=np.hstack([Ni,WR]);G=E@W[h]%p
   assert rank(G,p)==rank(np.hstack([S,W[h]]),p)-rank(S,p)
   es=[]
   for k in I[j+1:]:es.extend([np.outer(X[i],Y[k]).ravel()@V,np.outer(X[k],Y[i]).ravel()@V])
   T=np.array(es,dtype=np.int64).reshape(len(es),D)%p
   assert rank(np.vstack([E,T]),p)==rank(E,p)
   if qraw(a,b,r,len(I))>=0:assert rank(E,p)==rank(T,p)==2*(len(I)-j-1)
   blocks[h].append(G);gauge[h].append(T@W[h]%p)
   R=np.zeros((len(F),delta),dtype=np.int64);R[:,off[h]:off[h+1]]=G;rows.append(R)
 br=[rank(np.vstack(z),p) if z else 0 for z in blocks];gr=[rank(np.vstack(z),p) if z else 0 for z in gauge]
 assert all(x<=y for x,y in zip(gr,br));assert rank(np.vstack(rows) if rows else np.zeros((0,delta),dtype=np.int64),p)==sum(br)
 if explicit:assert gr==br==ds
 L=[np.vstack(f) for f in flags];best=-1
 for tau in (1,2,3,5,7,11,13):
  Z1=np.zeros((r,c),dtype=np.int64)
  for g,I in enumerate(ids):
   for j,i in enumerate(I):
    h=target[g][j]
    if h>=0:Z1[i,h]=pow(tau,j,p)
  Q=np.block([[L[g]@np.vstack([Z1[i,h]*U[i] for i in ids[g]])@W[h]%p for h in range(c)] for g in range(c)])
  rk=rank(Q,p)
  if rk>best:best=rk;chosen=Z1
  if best>=sum(br):break
 assert best>=sum(br)
 actual=None
 if literal:
  Z0=np.eye(c,dtype=np.int64)[np.repeat(np.arange(c),M)]
  for e in (1,2,3,5,7,11):
   actual=direct(X,Y,(Z0+e*chosen)%p,p)
   if actual>=a*b*c-delta+best:break
  assert actual>=a*b*c-delta+best
  if explicit:assert actual==a*b*c
 print(dict(shape=sh,r=r,p=p,explicit=explicit,initial=delta,flag=sum(br),gauge=sum(gr),first_order=best,literal=actual,suffix_checks=count),flush=True)
 return count

if __name__=='__main__':
 cases=[(3,3,3),(3,5,5),(4,4,4),(4,4,6),(5,5,5),(5,8,9),(6,6,6),(6,7,10),(7,8,9),(8,8,14),(7,11,12),(6,9,17)]
 total=0
 for sh in cases:
  for p in (1009,1013):total+=test(sh,p,False,sh in [(4,4,4),(5,8,9)])
 for p in (1009,1013):total+=test((7,11,12),p,True,True)
 print('SUMMARY',dict(samples=26,suffix_checks=total,explicit_full=2,literal_checks=6),flush=True)

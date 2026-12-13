#!/usr/bin/env python3
"""Compact head/core certificates, exact F_1009 arithmetic, no global Jacobian."""
import numpy as np
from functools import lru_cache
import json,sys
from pathlib import Path
P=1009
FORMATS={8:[9,10,15,16,33,34],10:[10,16,17,23,24,36,37,76,77],12:[12,14,17,25,26,33,34,45,46,70,71,145,146],14:[14,15,16,17,18,20,21,22,23,26],16:[20],18:[21,26,28],20:[20,21,34],22:[25,26],15:[15,17,26],17:[18,35],19:[23],21:[23,26],23:[23,24,26]}
class RNG:
 def __init__(self,s):self.s=s
 def draw(self,n):
  out=[]
  for _ in range(n):
   self.s=(1664525*self.s+1013904223)&0xffffffff;out.append((self.s>>8)%P)
  return np.array(out,dtype=np.int64)
def elim(A,n,full=False):
 A=np.array(A,dtype=np.int64).copy();rank=0;piv=[]
 for j in range(n):
  ids=np.flatnonzero(A[rank:,j])
  if not len(ids):continue
  k=rank+int(ids[0]);A[[rank,k]]=A[[k,rank]];A[rank,j:]=A[rank,j:]*pow(int(A[rank,j]),-1,P)%P
  ids=np.flatnonzero(A[:,j]) if full else np.flatnonzero(A[rank+1:,j])+rank+1;ids=ids[ids!=rank]
  A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[rank,j:])%P
  piv.append(j);rank+=1
  if rank==len(A):break
 return rank,A,piv
def null(A,n):
 A=np.array(A,dtype=np.int64).reshape(-1,n);rr,R,p=elim(A,n,True);free=[j for j in range(n) if j not in p];K=np.zeros((n,len(free)),dtype=np.int64);K[free,np.arange(len(free))]=1;K[p,:]=(-R[:rr,free])%P;assert np.all(A@K%P==0);return K
def packets(a,k,n1,n0,d,q):
 @lru_cache(None)
 def dp(i,j,b):
  if i+j==0:return (0,0,())
  best=None
  for x in range(i+1):
   for y in range(j+1):
    if not x+y or (i and not x):continue
    l=(x*n1+y*n0+d-1)//d
    if l>b:continue
    rec=dp(i-x,j-y,b-l)
    if rec is None:continue
    cand=(max(l,rec[0]),l+rec[1],((x,y,l),)+rec[2])
    if best is None or cand[:2]<best[:2]:best=cand
  return best
 sol=dp(k,a-k,q)
 if sol is None:return None
 i,j=0,k;out=[]
 for x,y,l in sol[2]:out.append((list(range(i,i+x))+list(range(j,j+y)),l));i+=x;j+=y
 return out
def check(a,m,seed,mode):
 D=a+2*m-2;r=(a*m*m+D-1)//D;q,k=divmod(r,a);h=m-2*q;H=h+2;d=a*(a-2*h-2)+4*k;N=a*h*h-k*(a+2*h-2)
 assert 0<=k<a and q*d-N==r*D-a*m*m and d>0 and N>0
 gen=RNG(seed)
 if mode=='coordinate':
  assert k<=h;Y=Z=np.eye(h,dtype=np.int64)[:k]
 else:Y=gen.draw(k*h).reshape(k,h);Z=gen.draw(k*h).reshape(k,h)
 K=[];active=[]
 for i in range(a):
  rows=[np.outer(Y[t],Z[t]).ravel()%P for t in range(k)]
  if i<k:
   for j in range(h):
    v=np.zeros((h,h),dtype=np.int64);v[j,:]=Z[i];rows.append(v.ravel())
   for j in range(h):
    v=np.zeros((h,h),dtype=np.int64);v[:,j]=Y[i];rows.append(v.ravel())
  Ki=null(rows,h*h);assert Ki.shape[1]==h*h-k-(2*h-2 if i<k else 0);K.append(Ki)
  if mode=='coordinate':
   assert np.all(Ki.sum(axis=0)==1);active.extend((i,int(j)//h,int(j)%h) for j in np.argmax(Ki,axis=0))
 offs=np.cumsum([0]+[x.shape[1] for x in K]).tolist();assert offs[-1]==N
 border=[(i,j,l) for i in range(a) for j in range(H) for l in range(H) if j<2 or l<2];B=len(border);assert B==4*a*(h+1);bi,bj,bl=np.array(border).T
 if mode=='coordinate':nt=1
 else:
  groups=packets(a,k,h*h-k-2*h+2,h*h-k,d,q)
  if groups is None:return None
  nt=max(l for _,l in groups)
 pool=[]
 for _ in range(nt):
  f=gen.draw(a*(a+2*H)).reshape(a,a+2*H);rows=[]
  for t in range(a):
   x,y,z=f[t,:a],f[t,a:a+H],f[t,a+H:]
   for l in range(a):
    row=np.zeros(B+N,dtype=np.int64);row[:B]=(bi==l)*y[bj]*z[bl]%P;row[B+offs[l]:B+offs[l+1]]=np.outer(y[2:],z[2:]).ravel()@K[l]%P;rows.append(row)
   for l in range(H):
    row=np.zeros(B+N,dtype=np.int64);row[:B]=(bj==l)*x[bi]*z[bl]%P
    if l>=2:
     for i in range(a):row[B+offs[i]:B+offs[i+1]]=x[i]*(z[2:]@K[i].reshape(h,h,-1)[l-2,:,:]%P)%P
    rows.append(row)
   for l in range(H):
    row=np.zeros(B+N,dtype=np.int64);row[:B]=(bl==l)*x[bi]*y[bj]%P
    if l>=2:
     for i in range(a):row[B+offs[i]:B+offs[i+1]]=x[i]*(y[2:]@K[i].reshape(h,h,-1)[:,l-2,:]%P)%P
    rows.append(row)
  for t in range(k):
   for l in range(2):
    row=np.zeros(B+N,dtype=np.int64);ids=(bi==t)&(bj==l)&(bl>=2);row[:B][ids]=Z[t,bl[ids]-2];rows.append(row)
   for l in range(2):
    row=np.zeros(B+N,dtype=np.int64);ids=(bi==t)&(bl==l)&(bj>=2);row[:B][ids]=Y[t,bj[ids]-2];rows.append(row)
  rb,R,_=elim(rows,B)
  if rb!=B:return None
  assert np.all(R[rb:,:B]==0)
  rs,S,_=elim(R[rb:,B:],N)
  if rs<min(d,N):return None
  pool.append(S[:rs,:])
 if mode=='coordinate':
  order=sorted(range(N),key=lambda j:active[j]);groups=[(order[j:j+d],1) for j in range(0,N,d)];assert len(groups)<=q
  for cols,_ in groups:
   if elim(pool[0][:,cols],len(cols))[0]!=len(cols):return None
  sizes=[len(c) for c,_ in groups]
 else:
  sizes=[]
  for slices,l in groups:
   cols=[j for i in slices for j in range(offs[i],offs[i+1])]
   if elim(np.concatenate(pool[:l],axis=0)[:,cols],len(cols))[0]!=len(cols):return None
   sizes.append(len(cols))
 return dict(a=a,m=m,h=h,q=q,k=k,d=d,N=N,seed=seed,mode=mode,templates=nt,groups=len(groups),max_columns=max(sizes),border=B,rows=len(rows))
def main():
 assert all(P%i for i in range(2,32));path=Path(__file__).with_name('audit.json')
 if '--search' not in sys.argv:
  data=json.loads(path.read_text());
  for c in data['passed']:
   assert check(c['a'],c['m'],c['seed'],c['mode'])==c;print('PASS',c['a'],c['m'],flush=True)
  print('ALL_REPLAYED',len(data['passed']));return
 data=json.loads(path.read_text()) if '--resume' in sys.argv else {'passed':[],'failed':[]}
 done={(c['a'],c['m']) for c in data['passed']}|{tuple(c) for c in data['failed']}
 for a,ms in FORMATS.items():
  for m in ms:
   if (a,m) in done or ('--small' in sys.argv and a>14):continue
   r=(a*m*m+a+2*m-3)//(a+2*m-2);q,k=divmod(r,a);h=m-2*q;result=None
   for mode in (['coordinate','packet'] if k<=h else ['packet']):
    for attempt in range(3):
     seed=1000003*a+1009*m+attempt;result=check(a,m,seed,mode)
     if result:break
    if result:break
   if result:data['passed'].append(result);print('PASS',result,flush=True)
   else:data['failed'].append([a,m]);print('FAIL',a,m,flush=True)
   path.write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':main()

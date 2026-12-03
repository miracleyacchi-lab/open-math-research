"""Independent geometric audit of the epsilon=0 row-reduced cycle.
Each cross direction is the actual product of two rank-one factors.
"""
from audit import *

def check(a,b,c,p):
 h,r,d,k,q,w,L,single=params(a,b,c);assert q>=1 and k>=c*q
 X,Y,Q,D,N=normal_data(a,b,r,p,9000000+a*100000+b*1000+c+p)
 def v(i,j):return np.kron(X[i],Y[j])@Q%p
 primary=[[] for _ in range(c)];transfer=[[] for _ in range(c)]
 for i in range(c):
  ids=list(range(i*q,(i+1)*q));carry=k+i;nxt=(i+1)%c
  for j in ids:
   special=[]
   for l in ids+[carry]:
    if l!=j:special.extend([v(j,l),v(l,j)])
   assert rank(special,p)==2*q
   # Extend the prescribed cross directions to a basis of D_j.
   base=list(special)
   for row in D[j]:
    if rank(base+[row],p)>len(base):base.append(row)
    if len(base)==h:break
   assert len(base)==h
   primary[i].extend(base[2*q:])
   # Keep one of each duplicated cross pair; delete own-carry zero rows.
   for l in ids:
    if j<l:primary[i].extend([v(j,l),v(l,j)])
   transfer[nxt].extend([v(j,carry),v(carry,j)])
   for l in ids:
    if j<l:transfer[nxt].extend([v(j,l),v(l,j)])
 H=[]
 for i in range(c):
  P=np.array(primary[i]);T=np.array(transfer[i]);assert P.shape[0]==q*h-q*(q+1) and T.shape[0]==q*(q+1)
  E=np.vstack([P,T])@N[k+i]%p;assert rank(E,p)==q*h
  H.append(N[k+i]@null(E,p)%p);assert H[-1].shape==(a*b-r,w)
 # Test the remaining rows of the leading residual matrix.
 B=k-c*q;R=np.zeros((B*h,c*w),dtype=np.int64);rng=Random(1234+p+a*100+b*10+c)
 for j in range(B):
  for i in range(c):R[j*h:(j+1)*h,i*w:(i+1)*w]=(D[c*q+j]@H[i]%p)*rng.randrange(1,p)%p
 rk=rank(R,p) if B and w else 0
 print('LEADING_RESIDUAL',a,b,c,p,'pure',c*q*h,'residual',rk,'target',c*w,'B',B,'q',q,'w',w,flush=True)
 return rk==c*w

if __name__=='__main__':
 cases=[(5,8,9),(5,8,8),(5,9,9),(6,6,6),(6,6,7),(6,8,8),(7,8,8),(7,9,10),(8,8,8),(8,10,12),(9,9,9),(9,10,12),(10,10,10),(10,12,15),(11,11,11),(12,12,12)]
 ok=total=0
 for a,b,c in cases:
  if params(a,b,c)[4]<1:continue
  for p in (1009,1013):ok+=check(a,b,c,p);total+=1
 print('LEADING_RESIDUAL_SUMMARY',ok,total)

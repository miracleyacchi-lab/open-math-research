def Q(a,b,k):
 A,B=a-k,b-k
 if A+B<k:return A*B
 lo,hi=max(0,k-B),min(A,k)
 z=max(lo,min(hi,(k+a-b)//2))
 return min(k*A+w*(b-a-k)+w*w for w in (z,min(hi,z+1)))
def ds(A,B,max_t):
 # For a fixed codimension d, remove first-axis dimensions first (B>=A).
 # Max loss is d*B for d<=A-1, then (A-1)*B+(d-A+1).
 return [0]+[(t+B-1)//B if t<=(A-1)*B else A-1+t-(A-1)*B for t in range(1,max_t+1)]
def savings(p,t,k,A,B,q):
 best=(p-1-t)*max(0,q-t)
 # For j>=1 the additional linear constraint grows linearly in j;
 # maximize j*(p-j*(t+1)) at the clipped integer vertex.
 jmax=min(k,p//(t+1))
 if not jmax:return best
 z=max(1,min(jmax,p//(2*(t+1))))
 for j in {z,min(jmax,z+1)}:
  best=max(best,(p-j*(t+1))*j*(max(1,A+B-1-t)))
 return best

def counts(a,b,c):
 L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;h=r-c
 old=new=fixed=both=0;maxp=min(c,E)
 for k in range(1,a):
  D=k*(L-k)-r+1
  if D<1:continue
  A,B=a-k,b-k;q=Q(a,b,k);m=k*(a+b-k)
  d=ds(A,B,min(maxp-1,A*B-1))
  for p in range(2,maxp+1):
   V=p*(m+c-p)-2*r*k
   for t in range(min(p-1,A*B-1)+1):
    z=max(t,1);loss=(r-p)*z+r*d[t]
    if V<=loss+(p-1-t)*max(0,q-t):continue
    old+=1
    x=V>loss+savings(p,t,k,A,B,q)
    y=p*D+(r-p)*min(D,p-z)>h*p
    new+=x;fixed+=y;both+=x and y
 return old,new,fixed,both
if __name__=='__main__':
 # exact optimized-vs-brute check of the multi-anchor expression
 n=0
 for p in range(2,70):
  for t in range(p):
   for k in (1,2,3,5,10,20,40):
    for A,B in ((1,1),(2,5),(5,5),(3,30),(30,50)):
     q=Q(A+k,B+k,k)
     assert savings(p,t,k,A,B,q)==max((p-j*(t+1))*max(0,q-t,j*(max(1,A+B-1-t))) for j in range(1,min(k,p//(t+1))+1))
     n+=1
 print('integer optimization checks',n)
 for A in range(1,15):
  for B in range(A,20):
   d=ds(A,B,A*B-1)
   for t in range(1,A*B):
    assert d[t]==min(i+j for i in range(A) for j in range(B) if i*B+j*A-i*j>=t)
 for a,b,c in [(5,6,7),(8,8,9),(10,10,11),(20,30,31),(10,50,75),(20,20,300),(50,100,150),(100,100,101),(20,200,300),(60,100,4000),(30,300,5000)]:
  print((a,b,c),counts(a,b,c),flush=True)

if __name__=='__main__':
 from math import isqrt
 n=0
 for a in (10000,10001,12345,20000,65536,1000000):
  for b in (a*a,a*a+1,10*a*a,10000*a*a):
   L=a+b-2
   for k in sorted({a//2,a//2+1,2*a//3,3*a//4,a-3,a-2,a-1}):
    K=k*(L-k);m=K+2*k;den=a*b-K;num=K*L
    if num<b*den:continue
    # a(m+c)/(f(c)*k) <= 2+12/a at both endpoints b and c*=num/den.
    assert a*(m+b)*(L+b)<= (2*a+12)*k*a*b*b//a  # multiply through after cancellation of a
    assert a*a*(m*den+num)<= (2*a+12)*k*K*den
    n+=2
    p=a+isqrt(a)//8
    for t in sorted({0,1,2,isqrt(a)//2-1,isqrt(a)//2,isqrt(a)//2+1,p-1}):
     if t<0:continue
     # Conservative lower bound using r<=ab, r>=ab/3; compare to exact
     # upper V/r <= (2+12/a)*p-2*a, since k<=a.
     U=(2*a+12)*p-2*a*a
     s=savings(p,t,k,a-k,b-k,Q(a,b,k))
     # loss/r >= (1-3p/(ab))*max(1,t)+s/(ab)
     assert a*((a*b-3*p)*max(1,t)+s)>U*a*b
     n+=1
 print('high-aspect endpoint and loss regressions',n)
"""Exact local normal-constraint Jacobian regression; not an H3 certificate."""
import numpy as np
P=1009
rng=np.random.default_rng(20261215)
def rank(M):
 M=np.array(M,dtype=np.int64,copy=True)%P
 if M.ndim!=2:raise ValueError(M.shape)
 r=0
 for j in range(M.shape[1]):
  ii=np.flatnonzero(M[r:,j]);
  if not len(ii):continue
  i=r+int(ii[0]);M[[r,i]]=M[[i,r]]
  M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
  M[r+1:]=(M[r+1:]-M[r+1:,j,None]*M[r])%P
  r+=1
  if r==M.shape[0]:break
 return r

def trial(a,b,k,j,t,mode):
 A,B=a-k,b-k
 C=np.roll(np.eye(k,dtype=np.int64),1,axis=1)
 X=np.vstack([np.eye(k,dtype=np.int64),rng.integers(P,size=(A,k))])
 Y=np.hstack([C,rng.integers(P,size=(k,B))]);G=X@Y%P
 assert rank(G)==k and all(G[i,i]==0 for i in range(j))
 # Both selected row and column sets of G are independent.
 assert rank(G[:j,:])==rank(G[:,:j])==j
 # Explicit normal coordinates: selected marked vectors first. For t=0
 # use remaining kernel directions of G, so its normal blocks are zero.
 KL=np.vstack([(-X[k:,:].T)%P,np.eye(A,dtype=np.int64)])
 # C is a permutation matrix, C^{-1}=C^T.
 KR=np.vstack([(-C.T@Y[:,k:])%P,np.eye(B,dtype=np.int64)])
 assert not np.any(KL.T@G%P) and not np.any(G@KR%P)
 blocks=[];dirs=[]
 for i in range(j):
  ei=np.eye(a,dtype=np.int64)[:,i:i+1];fi=np.eye(b,dtype=np.int64)[:,i:i+1]
  if mode==0 or t==0:
   U=np.hstack([ei,KL[:,:A-1]]);V=np.hstack([fi,KR[:,:B-1]])
  else:
   U=np.hstack([ei,np.eye(a,dtype=np.int64)[:,k:k+A-1]])
   V=np.hstack([fi,np.eye(b,dtype=np.int64)[:,k:k+B-1]])
  assert rank(U)==A and rank(V)==B
  assert rank(np.hstack([U,np.eye(a,dtype=np.int64)[:,:j]]))==A+j-1
  assert rank(np.hstack([V,np.eye(b,dtype=np.int64)[:,:j]]))==B+j-1
  N=(U.T@G@V%P).ravel();assert N[0]==0
  cols=[]
  if np.any(N):
   assert t>0;cols.append(N)
  while len(cols)<t:
   z=rng.integers(P,size=A*B);z[0]=0
   if rank(np.column_stack(cols+[z]))>len(cols):cols.append(z)
  T=np.column_stack(cols) if cols else np.zeros((A*B,0),dtype=np.int64)
  assert rank(T)==t
  # dG=dX Y+X dY, actual rank-k tangent, with all normal restrictions.
  M=[]
  for s in range(a):
   for h in range(k):M.append(np.outer(U[s,:],Y[h,:]@V).ravel()%P)
  for h in range(k):
   for s in range(b):M.append(np.outer(U.T@X[:,h],V[s,:]).ravel()%P)
  blocks.append(np.column_stack(M));dirs.append(T)
 D=np.zeros((j*A*B,j*t),dtype=np.int64)
 for i,T in enumerate(dirs):D[i*A*B:(i+1)*A*B,i*t:(i+1)*t]=T
 codim=rank(np.hstack([D,np.vstack(blocks)]))-j*t
 bound=j*max(1,A+B-1-t)
 assert codim>=bound,(a,b,k,j,t,mode,codim,bound)
 return codim,bound

if __name__=='__main__':
 n=exact=0;least=None
 for a,b,k in [(4,6,2),(5,8,3),(6,9,4),(8,10,4),(8,13,6),(9,12,5)]:
  A,B=a-k,b-k
  for j in range(1,k+1):
   for t in sorted({0,1,min(A*B-1,2),min(A*B-1,A+B-2),A*B-1}):
    for mode in (0,1):
     x,y=trial(a,b,k,j,t,mode);n+=1;exact+=x==y
 print('actual rank-k tangent quotient checks',n,'equal-bound cases',exact)

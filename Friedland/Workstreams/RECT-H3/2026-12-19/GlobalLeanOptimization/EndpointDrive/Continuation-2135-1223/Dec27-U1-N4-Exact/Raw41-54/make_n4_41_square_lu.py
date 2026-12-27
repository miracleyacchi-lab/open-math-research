"""Build the *actual* short 41×54 selected root matrix at original F1009
marks. Normalize the same raw native (256) product coordinates at the 133
marks first, then normalize each of 54 owners. Output swapped-order C rows
for a banded square-minor LU witness, not a Lean certificate by itself."""
from pathlib import Path
from n4_five_physical_screen import *
p=Path(__file__).resolve().parent;d=p/'n4-41-lu';d.mkdir(exist_ok=True);a=np.load(p/'N4-prime1009-41-54-sharp-channel-band3.npz')
x,y,g=a['x'],a['y'],a['G'];E=(x[:,:,None]*y[:,None,:]).reshape(133,256)%P
def nc(A):
 D=A.copy()%P;r,n=D.shape;i=0;v=[];piv=[];perm=list(range(r))
 for j in range(n):
  h=np.flatnonzero(D[i:,j])
  if not len(h):continue
  u=i+int(h[0]);D[[i,u]]=D[[u,i]];perm[i],perm[u]=perm[u],perm[i]
  v.append(perm[i]);piv.append(j);s=D[i]*pow(int(D[i,j]),-1,P)%P
  D=(D-D[:,j,None]*s[None,:])%P;D[i]=s;i+=1
  if i==r:break
 free=[u for u in range(n) if u not in set(piv)];N=np.zeros((n,len(free)),dtype=np.int64);N[free]=np.eye(len(free),dtype=np.int64);N[piv]=-D[:i,free]%P
 H=np.eye(i,dtype=np.int64);W=A[np.ix_(v,piv)].copy()
 for j in range(i):
  u=j+int(np.flatnonzero(W[j:,j])[0]);W[[u,j]]=W[[j,u]];H[[u,j]]=H[[j,u]];s=pow(int(W[j,j]),-1,P)
  b=W[j]*s%P;c=H[j]*s%P;f=W[:,j,None].copy();W=(W-f*b)%P;H=(H-f*c)%P;W[j]=b;H[j]=c
 assert not np.any(A@N%P);assert np.array_equal(mul(H,A[np.ix_(v,piv)]),np.eye(i,dtype=np.int64));assert np.array_equal(N[free],np.eye(len(free),dtype=np.int64));assert np.array_equal(mul(H,A[np.ix_(v,free)])%P,-N[piv]%P)
 return N,free,piv,v,H
Q,free,piv,v,H=nc(E);T=Q.reshape(16,16,123);R=[];rr=[];pr=[];vr=[];hr=[]
for j in range(54):
 M=np.vstack([(x[j,:,None,None]*T).sum(axis=0),(y[j,None,:,None]*T).sum(axis=1)])%P
 N,f,z,vi,h=nc(M);R.append(N);rr.append(f);pr.append(z);vr.append(vi);hr.append(h)
 assert N.shape==(123,93)
owners=[b for t in range(40,-1,-1) for b in range(t*54//41,(t+1)*54//41)]
# columns are rank-93 local free coords of the given owner in this order.
# rows are original weighted joint equations, projected onto the 123 global
# free coordinates (all-133 mark chart), decreasing z, then increasing s.
A=np.zeros((41*123,54*93),dtype=np.uint16)
for t in range(41):
 for bi,b in enumerate(owners):
  m=int(g[40-t,b]); 
  if m:A[123*t:123*t+123,93*bi:93*bi+93]=m*R[b]%P
A.tofile(d/'A.u16')
np.savez_compressed(d/'charts.npz',q=Q.astype('uint16'),free=free,piv=piv,row=v,left=H.astype('uint16'),R=np.array(R,'uint16'),rf=rr,rp=pr,rv=vr,rleft=np.array(hr,'uint16'),ownerOrder=owners)
print('133-mark global chart, 54x genuine polar chart (163 total constraints per owner), 210 scalar nonzeros, actual 5043 by 5022; all 55 chart two-sided exact echelon certificates generated',flush=True)

# Exact replay of external bridge construction, GF(1009).
# This is the coordinate witness regression. The arithmetic and full-Jacobian
# regression scripts and logs are also retained in the run's local package.
import numpy as np
P=1009
def rank(A):
 A=np.array(A,dtype=np.int64,copy=True)%P
 if not len(A):return 0
 j=0
 for k in range(A.shape[1]):
  hits=np.flatnonzero(A[j:,k])
  if not len(hits):continue
  i=j+int(hits[0]); A[[i,j]]=A[[j,i]]; A[j,k:]=A[j,k:]*pow(int(A[j,k]),-1,P)%P
  ids=np.flatnonzero(A[j+1:,k])+j+1
  if len(ids): A[ids,k:]=(A[ids,k:]-A[ids,k,None]*A[j,k:])%P
  j+=1
  if j==len(A):break
 return j

def test(a,b,c,joint):
 L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);C=g*(g+1);D=g*(g-1);X=L-C-Y
 assert g>=2 and X>0 and 2*g<a
 J=D if joint else 0
 assert b-2*g-1>=J
 delta=min(X,L-4*g-J-X,(a-2*g-1)//2+(b-2*g-1-J)//2)
 assert delta>=0
 xx=np.eye(a,dtype=np.int64); yy=np.eye(b,dtype=np.int64)
 A=range(1,g+1);B=range(g+1,2*g+1);R=list(range(2*g+1,a));Q=list(range(2*g+1,b))
 pairs=[(xx[i],yy[i]) for i in range(2*g+1)]
 alpha={};beta={}; donor=[]; skip=set(); incoming=[]
 if joint:
  for k in A:
   block=Q[(k-1)*(g-1):k*(g-1)]; u=xx[g+k]+xx[k]; v=yy[block].sum(axis=0)
   donor.append((u,v)); pairs.append((u,v)); skip.add((g+k,block[0]))
   for j,z in zip([j for j in A if j!=k],block):alpha[j,z]=-1
  for u,v in [(u,v) for i,(u,_) in enumerate(donor) for j,(_,v) in enumerate(donor) if i!=j]: incoming.append(np.outer(u,v).ravel())
 rows=R.copy(); cols=Q[J:]; slots=[]
 for seq,typ in [(cols,'c'),(rows,'r')]:
  while len(seq)>=2 and len(slots)<delta:
   slots.append((typ,[seq.pop(0),seq.pop(0)]))
 assert len(slots)==delta
 singles=[('c',[k]) for k in cols]+[('r',[k]) for k in rows]
 slots+=singles[:X-delta];assert len(slots)==X
 extra=[]
 for typ,ks in slots:
  if typ=='c':
   v=yy[ks].sum(axis=0);pairs.append((xx[0]+xx[1],v))
   if len(ks)==2:alpha[1,ks[1]]=1;extra.append(np.outer(xx[0],v).ravel())
  else:
   u=xx[ks].sum(axis=0);pairs.append((u,yy[0]+yy[1]))
   if len(ks)==2:beta[ks[1],1]=1;extra.append(np.outer(u,yy[0]).ravel())
 for u in list(B)+R:
  for v in list(B)+Q:
   if (u,v) in skip or u==v and u in B:continue
   x=xx[u].copy();y=yy[v].copy()
   if u in B:x+=xx[u-g];x+=alpha.get((u-g,v),0)*xx[0]
   if v in B:y+=yy[v-g];y+=beta.get((u,v-g),0)*yy[0]
   pairs.append((x,y))
 assert len(pairs)==r
 rad=np.array([np.outer(x,y).ravel() for x,y in pairs]);assert rank(rad)==r
 I=np.eye(a*b,dtype=np.int64).reshape(a,b,a*b)
 def tang(S):return np.array([I[u,v] for u in range(a) for v in range(b) if u in S or v in S])
 H0=tang([0]);HA=tang(A);HB=tang(B);HH=tang([0]+list(A))
 assert rank(np.vstack([rad,H0]))==r+L
 assert rank(np.vstack([rad,HA]))==r+g*L-D
 assert rank(np.vstack([rad,HH]))==a*b
 base=rank(np.vstack([rad,HB]));assert base==r+g*L-D
 cross=[I[0,j] for j in A]+[I[j,0] for j in A]
 assert rank(np.vstack([rad,HB,cross+extra+incoming]))==base+2*g+delta+J
 print((a,b,c),'joint',joint,'g,Y,X',g,Y,X,'external gain',delta,'local gain',2*g+delta+J,flush=True)

def scan():
 N=improved=closed=direct=long=zero=0; by_g={}; largest=0
 for a in range(4,26):
  for b in range(a,51):
   L=a+b-2
   for c in range(b+1,(a-1)*(b-1)):
    r=(a*b*c+L+c-1)//(L+c);E=a*b-r;g,Y=divmod(E,L);C=g*(g+1);D=g*(g-1);X=L-C-Y;K=r-g*c;S=K*L-c*Y
    if g<2 or X<=0 or Y<2*g or b<C+1:continue
    delta=min(X,Y-2*g,(a-2*g-1)//2+(b-2*g-1-D)//2)
    assert delta>=0 and 2*g<a
    k0=next((k for k in range(1,a) if r<=k*(L-k)),None)
    if k0 is None:continue
    N+=1;cap=min(K,c-2);cand={0,cap}
    for q in (2,3):
     for s in (c//q,c//q+1):
      if 0<=s<=cap:cand.add(s)
    def bd(s,d):
     n=c-s;u,v=sorted((2*g+d,min(Y,D)),reverse=True);j=min(s,n);j2=min(s,n-j);gain=j*u+j2*v
     return s*(L-Y)-gain+(K-s)*(L-k0)-S, n*Y-gain
    old=min(bd(s,0)[0] for s in cand);new=min(bd(s,delta)[0] for s in cand)
    assert new<=old
    if new<old:improved+=1;largest=max(largest,old-new)
    if old>0 and new<=0:
     closed+=1; long+=c>=L; zero+=S==0;by_g[g]=by_g.get(g,0)+1
     direct+=any(bd(s,delta)[1]==0 for s in cand)
 print(N,improved,closed,direct,long,zero,by_g,largest)
 assert (N,improved,closed,direct,long,zero,largest)==(73600,67115,149,147,129,1,6603)
if __name__=='__main__':
 for shape in [(7,7,8),(7,8,10),(6,10,11),(8,8,12),(6,12,13),(9,14,16),(9,15,18),(8,17,18),(10,14,20)]:
  for joint in [False,True]:test(*shape,joint)
 scan()

# Recorded original local run: 18/18 coordinate rank tests passed.
# Arithmetic: 73600 eligible; 67115 improved; 149 additionally sufficient,
# 147 direct; 129 c>=L; 1 S=0; by g {2:76,4:33,5:40}; maximum gain 6603.
# Separate actual shared-factor full replay:
# (7,7,8) 232/232; (7,8,10) 310/310; (6,11,12) 432/432;
# (7,9,12) 396/396; (7,11,15) 585/585.
# This consolidated remote file is not claimed byte-identical to the separately
# executed local scripts. The source proof is independent of finite checks.

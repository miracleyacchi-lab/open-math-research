"""Exact finite-field verification of arbitrary-ratio Cauchy batch constructions.
The mathematical proof, not finite extrapolation, establishes the general statements.
"""
import numpy as np
from numba import njit
from functools import lru_cache
from pathlib import Path
import json

@njit
def rref(M,P):
 M=M.copy()%P;m,n=M.shape;r=0;piv=np.empty(min(m,n),np.int64)
 for j in range(n):
  i=r
  while i<m and M[i,j]==0:i+=1
  if i==m:continue
  for k in range(n):v=M[i,k];M[i,k]=M[r,k];M[r,k]=v
  v=M[r,j];iv=1;e=P-2
  while e:
   if e%2:iv=iv*v%P
   v=v*v%P;e//=2
  for k in range(j,n):M[r,k]=M[r,k]*iv%P
  for i in range(m):
   if i!=r and M[i,j]:
    v=M[i,j]
    for k in range(j,n):M[i,k]=(M[i,k]-v*M[r,k])%P
  piv[r]=j;r+=1
  if r==m:break
 return M,piv[:r]
def rank(M,P):return len(rref(np.asarray(M,np.int64),P)[1])
def null(M,P):
 M=np.asarray(M,np.int64);R,piv=rref(M,P);n=M.shape[1];free=[i for i in range(n) if i not in piv];B=np.zeros((n,len(free)),np.int64)
 B[free,range(len(free))]=1;B[piv,:]=-R[:len(piv),free]%P
 assert np.all(M@B%P==0)
 return B
def solve(A,b,P):
 R,piv=rref(np.column_stack([A,b]),P);n=A.shape[1];assert len(piv)==n and np.array_equal(piv,np.arange(n));return R[:n,-1]
def inv(x,P):return pow(int(x)%P,-1,P)
def Kmat(s,f,P):
 t=len(s);assert len(set(s%P))==len(set(f%P))==t
 return np.array([[0 if i==j else int(f[j]-f[i])*inv(s[i]-s[j],P)%P for j in range(t)] for i in range(t)],np.int64)
def matrix(s,f,U,Y,P):
 t,h=U.shape;K=Kmat(s,f,P)
 return ((Y[:,None,:,None]*K.T[None,:,:,None]%P)*(U[None,:,None,:]-U[None,None,:,:])).reshape(h*t,h*t)%P
def assert_full(data,P):
 s,f,U,Y=data;t,h=U.shape
 assert Y.shape==(h,t) and rank(np.column_stack([np.ones(t,np.int64),U]),P)==h+1
 M=matrix(*data,P);assert rank(M,P)==rank(M.T,P)==h*t
 return data

def simplex(t):
 return np.vstack([np.eye(t-1,dtype=np.int64),np.zeros((1,t-1),np.int64)])
def simplex_Y(t):return np.column_stack([np.eye(t-1,dtype=np.int64),np.ones(t-1,np.int64)])
def complement_basis(B,one,P):
 C=one.reshape(-1,1).copy();out=[]
 for v in B.T:
  M=np.column_stack([C,v])
  if rank(M,P)>C.shape[1]:C=M;out.append(v)
 assert C.shape[1]==B.shape[1]
 return np.column_stack(out) if out else np.zeros((len(one),0),np.int64)

def dual(data,P,rng):
 s,f,U,Y=data;t,h=U.shape;L=null(Y,P)
 for i in range(100):
  lam=L@rng.integers(P,size=L.shape[1])%P
  if np.all(lam):break
 else:raise RuntimeError('full support')
 Y1=Y*lam[None,:]%P;assert np.all(Y1.sum(axis=1)%P==0)
 U2=complement_basis(null(Y1,P),np.ones(t,np.int64),P)
 Y2=null(np.column_stack([np.ones(t,np.int64),U]).T,P).T
 return assert_full((f.copy(),s.copy(),U2,Y2),P)

def glue(data1,data2,P):
 s1,f1,U1,Y1=data1;s2,f2,U2,Y2=data2;h=U1.shape[1];t=len(s1)+len(s2)
 assert U2.shape[1]==h
 for shift in range(P):
  if not(set(f1%P)&set((f2+shift)%P)):break
 f=np.r_[f1,(f2+shift)%P]
 for e in range(1,P):
  s=np.r_[(1+e*s1)%P,(2+e*s2)%P];F=e*f%P
  if len(set(s))!=t:continue
  D=(s,F,np.vstack([U1,U2]),np.column_stack([Y1,Y2]))
  if rank(matrix(*D,P),P)==t*h:return assert_full(D,P)
 raise RuntimeError(('glue',t,h,P))

def normal_data(t,h,P,rng):
 # Exact small universal base for the only isolated case (11,3).
 for i in range(100):
  s=rng.choice(np.arange(1,90),size=t,replace=False);f=rng.choice(np.arange(1,90),size=t,replace=False);U=rng.integers(0,50,size=(t,h));Y=rng.integers(0,50,size=(h,t));D=(s,f,U,Y)
  if all(rank(matrix(*D,P1),P1)==t*h and rank(np.column_stack([np.ones(t,np.int64),U]),P1)==h+1 for P1 in (1009,1013)):return D
 raise RuntimeError('base')

# Algebraic joining lemma for h odd >=3, t=2h+3.
def repair(h,P,rng):
 m=h+1;n=h+2;assert h>=3 and h%2
 for trial in range(20):
  sJ=rng.choice(np.arange(1,100),size=n,replace=False);fJ=sJ*sJ%P
  if len(set(fJ))<n or np.any((sJ[:,None]+sJ[None,:])%P==0):continue
  KJ=Kmat(sJ,fJ,P);iK=np.array([[0 if i==j else inv(KJ[i,j],P) for j in range(n)] for i in range(n)],np.int64)
  A=(sJ[:,None]-sJ[None,:])*iK%P
  kap=np.array([np.prod([(int(sJ[i])+int(sJ[j]))*inv(sJ[i]-sJ[j],P)%P for j in range(n) if i!=j],dtype=object)%P for i in range(n)],np.int64)
  if rank(A,P)!=n-1 or np.any(A@kap%P) or kap.sum()%P!=1:continue
  YJ=null(np.vstack([np.ones(n,np.int64),sJ]),P).T
  UJ=np.vstack([simplex(m),simplex(m).sum(axis=0)*inv(m,P)%P]);g=np.r_[np.ones(m,np.int64),-m]%P;assert not np.any(g@np.column_stack([np.ones(n,np.int64),UJ])%P)
  W=kap*np.array([inv(z,P) for z in g])%P
  L=[]
  for l in range(n):
   T=kap*g[l]%P*iK[:,l]%P;T[l]=-sum(T)%P;L.append(solve(YJ.T,T,P))
  L=np.array(L)
  DD=(W[:,None]*(L@YJ))%P;assert rank(DD,P)==(n-1)//2 and np.all((DD-DD.T)%P==0)
  PP=(YJ@A%P*W[None,:])@L%P;assert rank(PP,P)>0
  Bbase=YJ@A%P*W[None,:]%P
  # Choose c, D so D B_c is nonconstant and D P_c nonzero.
  for c in range(P):
   if c in fJ:continue
   omega=(fJ-c)%P;B=YJ@(A*W[None,:]%P*omega[:,None]%P)%P;PPc=(B*omega[None,:])@L%P
   if not rank(PPc,P):continue
   for atry in range(50):
    D=rng.integers(P,size=h);vals=D@B%P
    if np.any(D@PPc%P) and len(set(vals))>1:break
   else:continue
   break
  else:continue
  # Recover affine function DB_c on U-space by interpolating at the simplex.
  alpha=solve(np.column_stack([np.ones(m,np.int64),UJ[:m]]),vals[:m],P);assert np.all((np.column_stack([np.ones(n,np.int64),UJ])@alpha-vals)%P==0)
  slope=alpha[1:];assert np.any(slope);ii=int(np.flatnonzero(slope)[0]);v=np.zeros(h,np.int64);v[ii]=inv(slope[ii],P)
  Uk=(-alpha[0]*v)%P;Ui=Uk+v;H=null(slope.reshape(1,-1),P)
  UI=np.vstack([Ui,Uk,[(Uk+H[:,j])%P for j in range(h-1)]])
  assert UI.shape==(m,h) and np.array_equal((alpha[0]+UI@alpha[1:])%P,np.r_[1,np.zeros(h,np.int64)])
  # Choose Y_k, then h-1 ker(D) vectors, then Y_i general full-spark.
  DI=int(np.flatnonzero(D)[0]);yd=np.zeros(h,np.int64);yd[DI]=inv(D[DI],P);HD=null(D.reshape(1,-1),P)
  for retry in range(100):
   Yk=(yd+HD@rng.integers(P,size=h-1))%P
   if D@PPc@Yk%P:break
  else:continue
  base=np.column_stack([Yk,HD]);Yi=base@rng.integers(1,P,size=h)%P;YI=np.column_stack([Yi,Yk,HD]);assert all(rank(np.delete(YI,i,axis=1),P)==h for i in range(m))
  # Cauchy I internal K has a tunable simple zero at pair 0,1.
  sI=np.arange(1,m+1,dtype=np.int64);fI0=np.r_[c,c,np.arange(c+1,c+m-1)]%P
  if len(set(fI0[1:]))!=m-1:continue
  # Evaluate Schur coefficient explicitly without forming the giant inverse.
  lam=np.column_stack([np.ones(m,np.int64),UI]);R,piv=rref(np.hstack([lam,np.eye(m,dtype=np.int64)]),P);assert np.array_equal(R[:,:m],np.eye(m,dtype=np.int64));lJ=np.column_stack([np.ones(n,np.int64),UJ])@R[:,m:]%P
  assert np.array_equal(lJ[:,0],vals)
  # source affine functions of defective right kernel, evaluated at I.
  ellcoef=[]
  for j in range(n):ellcoef.append(solve(np.column_stack([np.ones(m,np.int64),UJ[:m]]),A[j,:m]*W[:m]%P,P))
  valsI=np.array(ellcoef)@np.column_stack([np.ones(m,np.int64),UI]).T%P
  pole=(D@PPc@Yk)%P;assert pole!=0
  # For nonzero delta, compute Schur scalar as sum of all ordered contributions.
  for delta in range(1,P):
   fI=fI0.copy();fI[1]=(c+delta)%P
   if len(set(fI))!=m or set(fI)&set(fJ):continue
   KI=Kmat(sI,fI,P);cross=(fJ[:,None]-fI[None,:])%P;Bout=YJ@(valsI*cross%P)%P
   val=0
   for i in range(m):
    ids=[k for k in range(m) if k!=i];sol=solve(YI[:,ids],Bout[:,i],P)
    for q,k in enumerate(ids):
     val=(val+int(sol[q])*inv(KI[k,i],P)*int(np.sum(cross[:,k]*lJ[:,i]%P*(L@YI[:,k]%P))%P))%P
   if val!=0:break
  else:continue
  # Verify actual Cauchy matrices at epsilon, not only the limiting coefficient.
  Jdata=(sJ,fJ,UJ,YJ);Idata=(sI,fI,UI,YI)
  assert rank(matrix(*Jdata,P),P)==n*h-1
  assert_full(Idata,P)
  for e in range(1,P):
   s=np.r_[(1+e*sI)%P,(0+e*sJ)%P];f=e*np.r_[fI,fJ]%P
   if len(set(s))!=m+n:continue
   # center order difference=1, so cross leading is fJ-fI.
   data=(s,f,np.vstack([UI,UJ]),np.column_stack([YI,YJ]))
   if rank(matrix(*data,P),P)==(m+n)*h:
    assert_full(data,P)
    print('repair',P,h,'P1 rank',rank(PP,P),'D rank',rank(DD,P),'pole',pole,'delta',delta,'schur',val,'epsilon',e,'trial',trial,flush=True)
    return data
 raise RuntimeError(('repair',h,P))

def make_builder(P):
 rng=np.random.default_rng(1234+P)
 counts={'dual':0,'join':0,'repair':0,'literal':0,'simplex':0,'empty':0}
 @lru_cache(None)
 def build(t,h):
  assert 0<=h<t
  if h==0:counts['empty']+=1;return np.arange(1,t+1),np.arange(1,t+1)**2,np.zeros((t,0),np.int64),np.zeros((0,t),np.int64)
  if h==t-1:
   counts['simplex']+=1;s=np.arange(1,t+1,dtype=np.int64);return assert_full((s,s*s%P,simplex(t),simplex_Y(t)),P)
  if h>(t-1)//2:
   counts['dual']+=1;return dual(build(t,t-1-h),P,rng)
  if t%2==0:
   if h%2 or t==2*h+2:w=h+1
   else:w=h+2
   counts['join']+=1;return glue(build(w,h),build(t-w,h),P)
  if h%2==0 and t>=2*h+3:
   counts['join']+=1;return glue(build(h+1,h),build(t-h-1,h),P)
  assert h>=3 and h%2 and t>=2*h+3
  if t==2*h+3:counts['repair']+=1;return repair(h,P,rng)
  if (t,h)==(11,3):counts['literal']+=1;return assert_full(normal_data(t,h,P,np.random.default_rng(1103)),P)
  w=h+3 if t==3*h+2 else h+1
  counts['join']+=1;return glue(build(w,h),build(t-w,h),P)
 return build,counts

if __name__=='__main__':
 import sys
 lim=int(sys.argv[1]) if len(sys.argv)>1 else 16
 for P in [1009,1013]:
  build,counts=make_builder(P);ok=0
  for t in range(2,lim+1):
   for h in range(1,t):
    if t%2 and min(h,t-1-h) in {1,(t-1)//2} and h!=t-1:continue
    data=build(t,h);assert_full(data,P);ok+=1
  print('all general Cauchy cases',P,ok,counts,flush=True)
 D=normal_data(11,3,1009,np.random.default_rng(1103));Path(__file__).with_name('BASE_11_3.json').write_text(json.dumps([x.tolist() for x in D],indent=2)+'\n');print('isolated seed exact both primes')
 print('ALL_DECLARED_TESTS_PASSED')

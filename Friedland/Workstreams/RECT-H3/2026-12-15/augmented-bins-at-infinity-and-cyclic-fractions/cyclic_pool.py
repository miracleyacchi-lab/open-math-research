from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import poolcheck as L
np=L.np;P=L.P;rank=L.rank;kernel=L.kernel;inv=L.inv
def extend(A,B):
 out=A.copy();rr=out.shape[1]
 assert rank(out)==rr
 for j in range(B.shape[1]):
  z=np.column_stack((out,B[:,j]))
  r=rank(z)
  if r>rr:out=z;rr=r
 return out
def inter(A,B):
 N=kernel(np.column_stack((A,-B%P)));X=A@N[:A.shape[1]]%P
 assert rank(X)==X.shape[1];return X
def flag(D,R):
 I=inter(D,R);X=extend(I,D);X=extend(X,R);X=extend(X,np.eye(D.shape[0],dtype=np.int64));return X,I.shape[1]
def rotate(D,R,T):
 X,a=flag(D,R);Y,b=flag(D,T)
 assert a==b==max(0,D.shape[1]+R.shape[1]-D.shape[0])
 U=Y@inv(X)%P
 assert rank(np.column_stack((D,U@D%P)))==D.shape[1]
 assert rank(np.column_stack((T,U@R%P)))==T.shape[1];return U
def lift(Y,W,U):
 K,M=Y.shape;LL=np.vstack((Y,np.ones(M,dtype=np.int64)));N=kernel(LL);I=inter(N,W)
 A=extend(I,N);a=A.shape[1];A=extend(A,W);A=extend(A,np.eye(M,dtype=np.int64))
 S=A[:,a:];D=LL@S%P;assert D.shape==(K+1,K+1)
 rot=np.eye(K+1,dtype=np.int64);rot[:K,:K]=U
 G=A.copy();G[:,a:]=S@inv(D)%P@rot%P@D%P
 G=G@inv(A)%P
 assert np.array_equal(LL@G%P,rot@LL%P)
 assert rank(np.column_stack((W,G@W%P)))==W.shape[1]
 return G
def pool(B,K,Ms,seed):
 rng=np.random.default_rng(seed);n=len(Ms);ks=[B-m for m in Ms]
 d=[Ms[h]-ks[(h+1)%n] for h in range(n)];assert min(d)>0 and max(d)<K-1 and all(m>K for m in Ms)
 cap=[m*(di+1) for m,di in zip(Ms,d)];lam=[c//K for c in cap];rem=[c%K for c in cap]
 assert all(rem)
 tdim=max(1,(sum(rem)+K-1)//K);ell=sum(lam)+tdim
 for trial in range(30):
  Pg=rng.integers(0,P,(K,B),dtype=np.int64);Ps=[rng.integers(0,P,(k,B),dtype=np.int64) for k in ks]
  out=[];offset=cursor=0
  for h,M in enumerate(Ms):
   Ph=Ps[h];Pf=Ps[(h+1)%n];Kf=Pf.shape[0];S=kernel(Ph);Y0=S@rng.integers(0,P,(M,M),dtype=np.int64)%P
   if rank(Y0)!=M:break
   gamma=(Pf@Y0%P)[0]
   if min(gamma)==0:break
   Y0=Y0*np.array([pow(int(x),P-2,P) for x in gamma])[None,:]%P
   Y=Pg@Y0%P;Q=Pf@Y0%P;W=kernel(Q)
   if W.shape[1]!=d[h] or rank(Y@W%P)!=d[h]:break
   tt=np.arange(1,M+1);v=rng.integers(0,P,M,dtype=np.int64)
   def rows(Y,Q):return L.raw(np.vstack((Y,np.zeros((Kf,M),dtype=np.int64))),tt,v,[Q])
   R0=rows(Y,Q)
   if R0 is None:break
   Z=rng.integers(0,P,(M,lam[h]+1),dtype=np.int64)
   Ap=L.matrix(R0,Z[:,:lam[h]])
   if rank(Ap)!=K*lam[h] or rank(L.matrix(R0,Z))!=cap[h]:break
   residual=kernel(Ap.T).T@L.matrix(R0,Z[:,[-1]])%P
   R=extend(np.zeros((K,0),dtype=np.int64),residual.T)
   coords=[(cursor+j)%K for j in range(rem[h])];cursor+=rem[h];T=np.eye(K,dtype=np.int64)[:,coords];D=Y@W%P
   if inter(D,R).shape[1]!=max(0,d[h]+rem[h]-K) or inter(D,T).shape[1]!=max(0,d[h]+rem[h]-K):break
   U=rotate(D,R,T);G=lift(Y,W,U);YY=Y0@G%P
   assert rank(YY)==M and not np.any(Ph@YY%P)
   Y2=Pg@YY%P;Q2=Pf@YY%P;assert np.array_equal(Y2,U@Y%P) and not np.any(Q2@W%P)
   R2=rows(Y2,Q2);assert R2 is not None
   Ap2=L.matrix(R2,Z[:,:lam[h]])
   assert rank(Ap2)==K*lam[h]
   Rspan=kernel(Ap2.T).T@L.matrix(R2,Z[:,[-1]])%P
   assert rank(Rspan)==rem[h] and rank(np.column_stack((T,Rspan.T)))==rem[h]
   Z2=np.zeros((M,ell),dtype=np.int64);Z2[:,offset:offset+lam[h]]=Z[:,:lam[h]]
   Z2[:,sum(lam):]=Z[:,[-1]]*np.array([pow(h+1,j,P) for j in range(tdim)])[None,:]%P
   out.append(L.matrix(R2,Z2));offset+=lam[h]
  else:
   got=rank(np.vstack(out));exp=min(sum(cap),K*ell);assert got==exp
   return got,cap,rem,tdim
 raise AssertionError((B,K,Ms))
if __name__=='__main__':
 cases=[(15,6,[8,9]),(16,7,[9,9]),(19,9,[10,10]),(18,7,[10,10,10]),(19,8,[10,10,11]),(22,9,[12,12,12]),(24,10,[13,13,13,13]),(21,8,[11,11,11])]
 co=0
 for B,K,Ms in cases:
  ks=[B-m for m in Ms];d=[Ms[h]-ks[(h+1)%len(Ms)] for h in range(len(Ms))]
  if not (min(d)>0 and max(d)<K-1 and all(m>K for m in Ms) and all(m*(di+1)%K for m,di in zip(Ms,d))):continue
  p=pool(B,K,Ms,5102+B+K);co+=1;print(B,K,Ms,p,flush=True)
 print('PASS',co,flush=True)

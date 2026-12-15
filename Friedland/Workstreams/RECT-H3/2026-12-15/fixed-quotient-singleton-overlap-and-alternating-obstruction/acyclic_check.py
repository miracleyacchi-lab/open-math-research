from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'../h3_g49'))
import poolcheck as L
np=L.np;P=L.P;rank=L.rank;kernel=L.kernel;inv=L.inv
def test(B,K,M0,M1,Kf,seed):
 rng=np.random.default_rng(seed)
 M=[M1,M0];ks=[Kf,B-M1];d=[m-k for m,k in zip(M,ks)];cc=[m*min(di+1,K) for m,di in zip(M,d)]
 lam=[c//K for c in cc];rem=[c%K for c in cc]
 if not all(rem):return None
 tdim=max(1,(sum(rem)+K-1)//K);ell=sum(lam)+tdim
 for _ in range(30):
  Pg=rng.integers(0,P,(K,B),dtype=np.int64);Pf=rng.integers(0,P,(Kf,B),dtype=np.int64)
  out=[];offset=cursor=0
  for h,m in enumerate(M):
   k=Pf.shape[0];T=np.vstack((Pg,Pf));rt=T.shape[0]
   if rank(T)!=rt:break
   # right inverse of actual fixed stack
   rr,_,piv=L.rank_reduce(T);J=np.zeros((B,rt),dtype=np.int64);J[piv,:]=inv(T[:,piv])
   Y=rng.integers(0,P,(B,m),dtype=np.int64)
   if rank(Y)!=m:break
   Q=Pf@Y%P;V=Pg@Y%P;tt=np.arange(1,m+1);v=rng.integers(0,P,m,dtype=np.int64)
   def rows(Y):
    return L.raw(np.vstack((Pg@Y%P,np.zeros((k,m),dtype=np.int64))),tt,v,[Pf@Y%P])
   r=rows(Y)
   if r is None:break
   Z=rng.integers(0,P,(m,lam[h]+1),dtype=np.int64)
   ap=L.matrix(r,Z[:,:lam[h]])
   if rank(ap)!=K*lam[h] or rank(L.matrix(r,Z))!=cc[h]:break
   res=kernel(ap.T).T@L.matrix(r,Z[:,[-1]])%P
   coords=[(cursor+j)%K for j in range(rem[h])];cursor+=rem[h]
   U=L.rotate_to(L.independent_rows(res,rem[h]),K,coords)
   D=np.vstack(((U@V-V)%P,np.zeros((k,m),dtype=np.int64)))
   Y2=(Y+J@D)%P
   if rank(Y2)!=m:break
   assert np.array_equal(Pf@Y2%P,Q)
   rr=rows(Y2);assert np.array_equal(rr,r@U.T%P)
   Z2=np.zeros((m,ell),dtype=np.int64);Z2[:,offset:offset+lam[h]]=Z[:,:lam[h]]
   Z2[:,sum(lam):]=Z[:,[-1]]*np.array([pow(h+1,j,P) for j in range(tdim)])[None,:]%P
   out.append(L.matrix(rr,Z2));offset+=lam[h]
   # actual quotient of the donor whose basis now fixed; next donor is directed to it.
   Pf=kernel(Y2.T).T
  else:
   got=rank(np.vstack(out));expect=min(sum(cc),K*ell)
   assert got==expect,(B,K,M,got,expect)
   return got,cc,lam,rem
 raise AssertionError((B,K,M0,M1,Kf))
if __name__=='__main__':
 n=0
 for case in [(15,6,10,9,7),(14,5,9,8,6),(16,7,10,9,7),(18,8,11,10,8),(16,6,9,10,7),(19,7,11,12,9)]:
  a=test(*case,seed=5120+sum(case))
  if a:n+=1;print(case,a,flush=True)
 print('PASS',n,flush=True)

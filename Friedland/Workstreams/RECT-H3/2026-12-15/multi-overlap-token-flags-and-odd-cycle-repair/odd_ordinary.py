from odd_pair import *
def test(k,seed):
 rng=np.random.default_rng(seed);B=2*k
 for tr in range(30):
  Pg=rng.integers(0,P,(k,B),dtype=np.int64);Ph=rng.integers(0,P,(k,B),dtype=np.int64);Pf=rng.integers(0,P,(k-1,B),dtype=np.int64)
  Y0=ker(Ph)@rng.integers(0,P,(k,k),dtype=np.int64)%P
  gm=(Pf@Y0%P)[0]
  if rank(Y0)!=k or not min(gm):continue
  Y0=Y0*np.array([pow(int(x),P-2,P) for x in gm])[None,:]%P
  Y=Pg@Y0%P;Q=Pf@Y0%P
  if rank(Y)!=k:continue
  t=np.arange(1,k+1);v=rng.integers(0,P,k,dtype=np.int64)
  R=PL.raw(np.vstack((Y,np.zeros((k-1,k),dtype=np.int64))),t,v,[Q])
  if R is None:continue
  Z=rng.integers(0,P,(k,2),dtype=np.int64);A=PL.matrix(R,Z)
  if rank(A)!=2*k-1:continue
  left=ker(A.T)[:,0];right=ker(A)[:,0]
  for tr2 in range(10):
   Bmat=rng.integers(0,P,(k,k),dtype=np.int64)
   if rank(Bmat)!=k:continue
   X=rng.integers(0,P,(k,1),dtype=np.int64);Zb=rng.integers(0,P,(k,2),dtype=np.int64)
   C0=PL.matrix(R,X);D0=PL.matrix(Bmat[:,None,:],Zb)
   val=int(left@C0%P@L.inv(Bmat)%P@D0%P@right%P)
   if not val:continue
   for ep in (1,2,3,7,11):
    AA=np.block([[A,ep*C0%P],[ep*D0%P,Bmat]])
    rr=rk(AA)
    if rr==3*k:return k,3*k-1,rr,val,ep
 raise AssertionError(k)
if __name__=='__main__':
 for k in range(3,26,2):
  for j in range(3):print(test(k,52510000+k*100+j),flush=True)
 print('PASS 36',flush=True)

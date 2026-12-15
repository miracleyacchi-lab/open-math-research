from finite_windows import *
a,b,c=5,10,15
seed=7901015
L,R,E,_=classify(a,b,c)
rng=np.random.Generator(np.random.PCG64(seed))
X=rng.integers(0,P,size=(R,a),dtype=np.int64)
Y=rng.integers(0,P,size=(R,b),dtype=np.int64)
Z=np.concatenate((np.eye(c,dtype=np.int64),rng.integers(0,P,size=(R-c,c),dtype=np.int64)),axis=0)
raw=[]
for x,y,z in zip(X,Y,Z):
 raw.extend(np.einsum('ui,j,k->uijk',np.eye(a,dtype=np.int64),y,z).reshape(a,-1))
 raw.extend(np.einsum('i,vj,k->vijk',x,np.eye(b,dtype=np.int64),z).reshape(b,-1))
 raw.extend(np.einsum('i,j,wk->wijk',x,y,np.eye(c,dtype=np.int64)).reshape(c,-1))
r=len(echelon(np.array(raw,dtype=np.int64)%P)[1]);assert r==a*b*c
print(a,b,c,seed,r,a*b*c)

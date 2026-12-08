"""Exact finite certificates for the uniform paired pole construction. Requires numpy."""
import numpy as np, hashlib, json

def arr(key,shape):
    return np.array([1+int.from_bytes(hashlib.sha256((key+':'+str(i)).encode()).digest()[:8],'big')%997 for i in range(np.prod(shape))],dtype=np.int64).reshape(shape)

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0;pv=[]
    for j in range(A.shape[1]):
        h=np.flatnonzero(A[k:,j])
        if not h.size:continue
        i=k+int(h[0]);A[[k,i]]=A[[i,k]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        d=A[:,j].copy();d[k]=0;A=(A-d[:,None]*A[k])%p;k+=1;pv.append(j)
        if k==A.shape[0]:break
    return A,pv

def ker(M,p):
    A,pv=rr(M,p);fr=[i for i in range(A.shape[1]) if i not in pv];K=np.zeros((A.shape[1],len(fr)),dtype=np.int64)
    K[fr,np.arange(len(fr))]=1;K[pv,:]=-A[:len(pv),fr]%p
    assert not np.any(M@K%p)
    return K

def rank(M,p):return len(rr(M,p)[1])

def inv(A,p):
    n=len(A);R,pv=rr(np.c_[A,np.eye(n,dtype=np.int64)],p);assert pv==list(range(n));return R[:,n:]

X3=np.array([[1,0],[0,1],[1,1]],dtype=np.int64);xm=np.array([1,2],dtype=np.int64)
Y0=np.eye(4,dtype=np.int64); Z0=arr('base-z',(4,3))
Y=arr('template-y',(15,4))

def local(YG,ZG,i,p):
    """2x4x9 partial tangent, own labels i's three points in one plane."""
    Yall=np.vstack([Y0,YG]);Zall=np.vstack([np.c_[Z0,np.zeros((4,6),dtype=np.int64)],ZG]); rows=[]
    for y,z in zip(Yall,Zall):
        for x in np.eye(2,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,y,z).ravel())
    for k,x in enumerate(X3):
        j=4+3*i+k;y,z=Yall[j],Zall[j]
        for e in np.eye(4,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,e,z).ravel())
        for e in np.eye(9,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,y,e).ravel())
    K=ker(np.array(rows),p)
    assert K.shape==(72,1),K.shape
    return K[:,0].reshape(2,4,9)

def base(p):
    rows=[]
    for y,z in zip(Y0,Z0):
        for x in np.eye(2,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,y,z).ravel())
    for i,x in enumerate(X3):
        y,z=Y0[i],Z0[i]
        for e in np.eye(4,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,e,z).ravel())
        for e in np.eye(3,dtype=np.int64):rows.append(np.einsum('i,j,k->ijk',x,y,e).ravel())
    K=ker(np.array(rows),p);assert K.shape==(24,1)
    return K[:,0].reshape(2,4,3)

def Rchart(Y,dY,i,p):
    T=np.einsum('ij,ik->ijk',X3,Y[3*i:3*i+3]).reshape(3,8)%p
    dT=np.einsum('ij,ik->ijk',X3,dY[3*i:3*i+3]).reshape(3,8)%p
    _,pv=rr(T,p);assert len(pv)==3
    R=ker(T,p);dR=np.zeros_like(R);dR[pv]=-inv(T[:,pv],p)@dT@R%p
    assert not np.any((T@dR+dT@R)%p)
    return R.reshape(2,4,5),dR.reshape(2,4,5)

def cross(R,Y,Z):
    return np.einsum('aph,ip,ik->iahk',R,Y,Z[:,3:]).reshape(30,30)

def rhs(F,Y,Z,p):return -np.einsum('apk,ip,ik->ia',F[:,:,:3],Y,Z[:,:3]).reshape(30)%p

def grad(F):
    return np.r_[np.einsum('a,apk,k->p',xm,F[:,:,:3],Z0[-1]),np.einsum('a,apk,p->k',xm,F,Y0[-1])]

# A and B each have five triples: two pure probe pairs, one designated label.
# The designated labels of each group are independent of the probe pairs.
A0=arr('pair-v2-A-designated',(5,4));B0=arr('pair-v2-B-designated',(5,4)); A1=arr('pair-v2-A-other',(5,4));B1=arr('pair-v2-B-other',(5,4))
YY=[np.stack([A1,A1+B0,A0],axis=1).reshape(15,4),np.stack([B1,B1+A0,B0],axis=1).reshape(15,4)]
ZZ=[]
for g in range(2):
    z=np.c_[arr('pair-v2-z-base-'+str(g),(15,3)),np.zeros((15,6),dtype=np.int64)]
    for i in range(5):z[3*i:3*i+2,3+i]=1
    # remaining two in sixth column and three cross probes
    for i in range(2):z[3*i+2,8]=1
    for i,(u,v) in enumerate([(0,1),(2,3),(4,5)],2):z[3*i+2,3+u]=z[3*i+2,3+v]=1
    ZZ.append(z)
VV=arr('pair-v2-velocity',(15,4))

def make_pair(key):
 a=arr(key+':A0',(5,4));b=arr(key+':B0',(5,4));u=arr(key+':A1',(5,4));v=arr(key+':B1',(5,4))
 ys=[np.stack([u,u+b,a],axis=1).reshape(15,4),np.stack([v,v+a,b],axis=1).reshape(15,4)]
 zs=[np.c_[arr(key+':z'+str(g),(15,3)),ZZ[g][:,3:]] for g in range(2)]
 ys[1]+=arr(key+':dy',(15,4))
 return list(zip(ys,zs))

def full_factors(groups):
 h=len(groups);r=15*h+4;d=10*h+2;b=6*h+3
 X=np.zeros((r,d),dtype=np.int64);Y=np.zeros((r,4),dtype=np.int64);Z=np.zeros((r,b),dtype=np.int64)
 X[:3,:2]=X3;X[3]=np.tile(xm,5*h+1);Y[:4]=Y0;Z[:4,:3]=Z0
 for g,(yg,zg) in enumerate(groups):
  sl=slice(4+15*g,4+15*(g+1));Y[sl]=yg;Z[sl,:3]=zg[:,:3];Z[sl,3+6*g:3+6*(g+1)]=zg[:,3:]
  for i in range(5):X[4+15*g+3*i:4+15*g+3*i+3,2+10*g+2*i:2+10*g+2*i+2]=X3
 return X,Y,Z

def local_system(groups,p):
 h=len(groups);baseF=base(p); cols=[]
 for own,i in [(-1,0)]+[(g,i) for g in range(h) for i in range(5)]:
  F=baseF if own==-1 else local(*groups[own],i,p)
  yy=Y0[:3] if own==-1 else groups[own][0]
  R,_=Rchart(yy,0*yy,i,p)
  Hs=[F[:,:,:3]]
  for j,(Yg,Zg) in enumerate(groups):
   if j==own:Hs.append(F[:,:,3:]);continue
   T=cross(R,Yg,Zg)%p
   assert rank(T,p)==30,(own,i,j,rank(T,p))
   k=inv(T,p)@rhs(F,Yg,Zg,p)%p
   Hs.append(np.einsum('aph,hk->apk',R,k.reshape(5,6))%p)
  FF=np.concatenate(Hs,axis=2)%p
  cols.append(grad(FF)%p)
  # verify the lifted conormal directly against every original radial pair,
  # and the own long-arm equations at its three labels.
  XX,Yall,Zall=full_factors(groups)
  assert not np.any(np.einsum('apk,ip,ik->ia',FF,Yall,Zall)%p)
  start=0 if own==-1 else 4+15*own+3*i
  for j,x in enumerate(X3):
   assert not np.any(np.einsum('a,apk,k->p',x,FF,Zall[start+j])%p)
   assert not np.any(np.einsum('a,apk,p->k',x,FF,Yall[start+j])%p)
 M=np.array(cols).T%p
 return rank(M,p),len(cols)

def certificates(p):
    F0=base(p);R0,_=Rchart(Y0[:3],0*Y0[:3],0,p)
    assert np.any(grad(F0)%p)
    for own in (0,1):
        other=1-own;cols=[];lams=[];values=[]
        for i in range(5):
            F=local(YY[own],ZZ[own],i,p)
            R,dR=Rchart(YY[own],VV if own else 0*VV,i,p)
            T=cross(R,YY[other],ZZ[other])%p
            dT=(cross(dR,YY[other],ZZ[other])+cross(R,VV if other else 0*VV,ZZ[other]))%p
            K=ker(T,p);C=ker(T.T,p)
            assert K.shape==(30,1) and C.shape==(30,1)
            L=C.T@dT@K%p;v=C.T@rhs(F,YY[other],ZZ[other],p)%p
            assert L[0,0] and v[0];lams.append(int(L[0,0]));values.append(int(v[0]))
            g=K@inv(L,p)@v%p
            assert not np.any(T@g%p)
            assert np.array_equal(C.T@dT@g%p,v)
            H=np.einsum('aph,hk->apk',R,g.reshape(5,6))%p
            cols.append(np.einsum('a,apk,p->k',xm,H,Y0[-1])%p)
        assert rank(np.array(cols).T,p)==5
        print('pole',p,own,'cross ranks 29, derivatives',lams,'rhs',values,'gradient rank 5')
        T=cross(R0,YY[own],ZZ[own])%p;assert rank(T,p)==30
        H=inv(T,p)@rhs(F0,YY[own],ZZ[own],p)%p
        Fbase=np.concatenate([F0,np.einsum('aph,hk->apk',R0,H.reshape(5,6))%p],axis=2)
        W=np.array([grad(Fbase)]+[grad(local(YY[own],ZZ[own],i,p)) for i in range(5)]).T%p
        assert rank(W,p)==6
        for i in range(5):
            R,_=Rchart(Y,0*Y,i,p);assert rank(cross(R,YY[own],ZZ[own])%p,p)==30
        print('base/intercluster/singleton',p,own,'PASS')

if __name__=='__main__':
    G=[(YY[0],ZZ[0]),(YY[1]+VV,ZZ[1])]
    H=make_pair('other-pair-fixed')
    for p in (1009,1013):
        certificates(p)
        for groups in [[G[0]],G,G+[H[0]],G+H]:
            rk,n=local_system(groups,p);assert rk==n
            print('actual',len(groups),p,rk,n)

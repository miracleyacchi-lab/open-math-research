from verify import *
from math import prod
from sympy import isprime,primitive_root

def inv(A,p):
    d=A.shape[0]
    R,pi=rref(np.hstack([A,np.eye(d,dtype=np.int64)]),p)
    assert pi[:d]==list(range(d))
    X=R[:,d:];assert np.array_equal(A@X%p,np.eye(d,dtype=np.int64))
    return X

def diag_blocks(mats):
    rs=np.cumsum([0]+[x.shape[0] for x in mats]);cs=np.cumsum([0]+[x.shape[1] for x in mats]);out=np.zeros((rs[-1],cs[-1]),dtype=np.int64)
    for i,x in enumerate(mats):out[rs[i]:rs[i+1],cs[i]:cs[i+1]]=x
    return out

def exact_coefficients(a,b,c,r,p,seed):
    B=blocks(a,b,c,r);n=a+b+c;N=a*b*c
    cs=np.cumsum([0]+[M.shape[1] for _,M in B]);J0=diag_blocks([M for _,M in B]);J1=np.zeros((r*n,N),dtype=np.int64);J2=np.zeros_like(J1)
    rng=np.random.default_rng(seed);delta=rng.integers(0,p,size=(r,n),dtype=np.int64);delta[0]=0
    modes=np.arange(r)
    # Fourier coefficient of pairwise product of the perturbation polynomials
    # for each two-axis coordinate pair.
    conv={}
    for lo,hi in [(range(a),range(a,a+b)),(range(a),range(a+b,n)),(range(a,a+b),range(a+b,n))]:
        for i in lo:
            for j in hi:
                conv[i,j]=np.array([np.sum(delta[:,i]*delta[(s-modes)%r,j])%p for s in modes],dtype=np.int64)
    for t,(T,M) in enumerate(B):
        for k,(i,j,l) in enumerate(T):
            j+=a;l+=a+b;col=cs[t]+k
            for u in range(r):
                s=(u-t)%r
                J1[[u*n+i,u*n+j,u*n+l],col]=[(delta[s,j]+delta[s,l])%p,(delta[s,i]+delta[s,l])%p,(delta[s,i]+delta[s,j])%p]
                J2[[u*n+i,u*n+j,u*n+l],col]=[conv[j,l][s],conv[i,l][s],conv[i,j][s]]
    K=diag_blocks([null(M,p) for _,M in B]);L=diag_blocks([null(M.T,p) for _,M in B]);P=[];C=[]
    for t,(_,M) in enumerate(B):
        _,ci=rref(M,p);_,pi=rref(M[:,ci].T,p)
        P.extend(t*n+i for i in pi);C.extend(cs[t]+i for i in ci)
    A=J0[np.ix_(P,C)]; Ainv=inv(A,p)
    R1=L.T@J1@K%p
    R2=(L.T@J2@K-(L.T@J1[:,C]%p)@Ainv%p@(J1[P,:]@K%p))%p
    K1=null(R1,p);L1=null(R1.T,p);S=L1.T@R2@K1%p
    result=dict(format=(a,b,c),r=r,p=p,initial_rank=len(C),initial_defect=K.shape[1],first_rank=rank(R1,p),second_rank=rank(S,p),target=N)
    assert result['initial_rank']+result['initial_defect']==N
    assert result['first_rank']==first_variation(a,b,c,r,p,seed=seed,tries=1)['derivative_rank']
    # Literal untransformed Jacobian at epsilon=1, with rth root in F_p.
    assert (p-1)%r==0
    zeta=pow(int(primitive_root(p)),(p-1)//r,p)
    powers=np.array([pow(zeta,l,p) for l in range(r)],dtype=np.int64)
    alpha,beta,gamma=weights(a,b,c,r); ex=np.array(alpha+beta+gamma,dtype=np.int64)
    F=powers[(modes[:,None]*ex[None,:])%r]*(1+powers[(modes[:,None]*modes[None,:])%r]@delta%p)%p
    J=np.zeros((r*n,N),dtype=np.int64)
    for l in range(r):
      for i in range(a):
       for j in range(b):
        for k in range(c):
         x,y,z=F[l,i],F[l,a+j],F[l,a+b+k];col=(i*b+j)*c+k
         J[[l*n+i,l*n+a+j,l*n+a+b+k],col]=[y*z%p,x*z%p,x*y%p]
    # Independent direct rank and Fourier equality (after changing column order).
    column_order=[(i*b+j)*c+k for T,_ in B for i,j,k in T]
    JJ=np.zeros_like(J)
    for u in range(r):
      for m in range(n):
        JJ[u*n+m,:]=powers[((-modes*(u-ex[m]))%r)]@J[m::n,:]%p*pow(r,-1,p)%p
    assert np.array_equal(JJ[:,column_order],(J0+J1+J2)%p)
    result['literal_rank']=rank(J,p)
    print('SECOND',result,flush=True)
    return result

if __name__=='__main__':
  for a,b,c in [(5,8,9),(6,7,10),(4,4,4),(3,3,3),(3,5,5)]:
    r=expected(a,b,c)
    primes=[];l=2
    while len(primes)<2:
      p=l*r+1;l+=1
      if p>=101 and isprime(p):primes.append(p)
    for p in primes:
      exact_coefficients(a,b,c,r,p,seed=54321+p)

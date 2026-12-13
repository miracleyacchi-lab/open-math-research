"""Independent direct three-arm verification of four block-torus anchors.
Python + NumPy; run normally (not -O). All arithmetic mod prime 1009.
"""
import numpy as np
P=1009
CASES=[(12,145,((1,1),(4,0))), (9,217,((1,1),(1,1),(3,5))),
       (13,781,((1,0),(1,0),(1,0),(4,10))), (11,441,((1,0),(1,0),(1,1),(1,1),(1,1)))]
def rref(M,n):
    M=np.array(M,dtype=np.int64,copy=True)%P;p=[];t=0
    for j in range(n):
        z=np.flatnonzero(M[t:,j])
        if not len(z):continue
        i=t+z[0];M[[i,t]]=M[[t,i]];M[t]=M[t]*pow(int(M[t,j]),-1,P)%P
        u=M[:,j].copy();u[t]=0;M=(M-u[:,None]*M[t])%P;p.append(j);t+=1
        if t==len(M):break
    return M,p
def null(M,n):
    R,p=rref(np.array(M).reshape(-1,n),n);f=[j for j in range(n) if j not in p];K=np.zeros((n,len(f)),dtype=np.int64)
    K[f,np.arange(len(f))]=1
    if p:K[p,:]=-R[:len(p),f]%P
    return K
def check(a,m,bs):
    h=sum(b for b,t in bs);k=sum(t for b,t in bs);q=(m-h)//2;r=(a*m*m+a+2*m-3)//(a+2*m-2)
    d=a*(a-2*h-2)+4*k;N=a*h*h-k*(a+2*h-2)
    assert m==2*q+h and 0<=k<a and r==a*q+k and d>0
    Y=[];Z=[];o=[];offs=[0]
    for u,(b,t) in enumerate(bs):
        assert 0<=t<=(b-1)**2+1
        sl=slice(offs[-1],offs[-1]+b);offs.append(sl.stop)
        for j in range(t):
            x=pow(11,j,P);y=np.zeros(h,dtype=np.int64);z=y.copy()
            y[sl]=[pow(x,v,P) for v in range(b)];z[sl]=[pow(x,max(1,b-1)*v,P) for v in range(b)]
            Y.append(y);Z.append(z);o.append(u)
    Y=np.array(Y,dtype=np.int64).reshape(k,h);Z=np.array(Z,dtype=np.int64).reshape(k,h);o += [-1]*(a-k)
    reps={};total=used=components=0
    for i,t in enumerate(o):
        for u,(b,l) in enumerate(bs):
            for v,(c,s) in enumerate(bs):
                n=(b-(t==u))*(c-(t==v))-(l-(t==u) if u==v else 0)
                rr=slice(offs[u],offs[u+1]);cc=slice(offs[v],offs[v+1]);C=np.einsum('ti,tj->tij',Y[:,rr],Z[:,cc]).reshape(k,b*c)
                if i<k:C=np.vstack((C,np.kron(np.eye(b,dtype=np.int64),Z[i,cc]),np.kron(Y[i,rr],np.eye(c,dtype=np.int64))))
                K=null(C,b*c);assert K.shape==(b*c,n) and not np.any(C@K%P)
                if not n:continue
                total+=n;used+=(n+d-1)//d;components+=1
                key=(None if t==-1 else bs[t],bs[u],bs[v],t==u,t==v,u==v,n)
                W=np.zeros((a,h,h,n),dtype=np.int64);W[i,rr,cc,:]=K.reshape(b,c,n);reps[key]=W
    assert total==N and used<=q
    A=np.eye(a,dtype=np.int64);H=np.eye(h+2,dtype=np.int64);ii=np.ones((h+2,h+2),dtype=bool);ii[2:,2:]=False
    L=max((W.shape[-1]+d-1)//d for W in reps.values());rng=np.random.default_rng(2026121400+10000*a+m);pool=[]
    def arms(x,y,z):return np.vstack((np.kron(A,np.kron(y,z)),np.kron(x,np.kron(H,z)),np.kron(x,np.kron(y,H))))
    for _ in range(L):
        X=rng.integers(0,P,(a,a));y=rng.integers(0,P,(a,h+1));z=rng.integers(0,P,(a,h+1))
        y=np.c_[np.ones(a,dtype=np.int64),y];z=np.c_[np.ones(a,dtype=np.int64),z]
        M=[arms(X[i],y[i],z[i]) for i in range(a)]
        for j in range(k):
            yy=np.r_[0,0,Y[j]];zz=np.r_[0,0,Z[j]]
            M.append(np.vstack((np.kron(A[j],np.kron(H[:2],zz)),np.kron(A[j],np.kron(yy,H[:2])))))
        M=np.vstack(M).reshape(-1,a,h+2,h+2)%P;B=M[:,:,ii].reshape(len(M),-1);C=M[:,:,2:,2:].reshape(len(M),-1)
        pool.append((B,C))
    checks=0
    for W in reps.values():
        n=W.shape[-1];ell=(n+d-1)//d;S=[]
        for B,C in pool[:ell]:
            p=B.shape[1];R,piv=rref(np.c_[B,C@W.reshape(a*h*h,n)%P],p);assert len(piv)==p
            S.append(R[p:,p:]);checks+=1
        assert len(rref(np.vstack(S),n)[1])==n
    print(a,m,'N',N,'components',components,'orbits',len(reps),'width',max(W.shape[-1] for W in reps.values()),'head_checks',checks,'unique_templates',L,'PASS')
if __name__=='__main__':
    assert __debug__ and all(P%i for i in range(2,32))
    for case in CASES:check(*case)

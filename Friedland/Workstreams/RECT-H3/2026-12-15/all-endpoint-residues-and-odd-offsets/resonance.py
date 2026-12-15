"""Exact finite-field normalized source/receiver witness (not literal full tensor rank)."""
import numpy as np
from math import isqrt

def prime(n,b):
    p=((max(1009,b*n+100)-1)//n+1)*n+1
    while any(p%i==0 for i in range(2,isqrt(p)+1)):p+=n
    return p

def rref(A,P):
    A=np.array(A,dtype=np.int64).copy()%P
    t=0;piv=[]
    for j in range(A.shape[1]):
        ids=np.flatnonzero(A[t:,j])
        if not len(ids):continue
        i=t+ids[0]
        A[[i,t]]=A[[t,i]];A[t,j:]=A[t,j:]*pow(int(A[t,j]),-1,P)%P
        vals=A[:,j].copy();vals[t]=0
        A[:,j:]=(A[:,j:]-vals[:,None]*A[t,j:])%P
        piv.append(j);t+=1
        if t==A.shape[0]:break
    return A,piv

def rank(A,P):return len(rref(A,P)[1])
def null(A,P):
    M,piv=rref(A,P)
    frees=sorted(set(range(M.shape[1]))-set(piv))
    W=np.zeros((len(frees),M.shape[1]),dtype=np.int64)
    W[np.arange(len(frees)),frees]=1
    W[:,piv]=-M[:len(piv),frees].T%P
    return W

def exact(a,u):
    alpha=a-1;n=2*u-1;b=alpha*u-alpha+2
    G=a-4;E=2*b+a-3;outside=b-n;N=2*u+outside
    p=n;q=n+1;o=n+2
    assert n+3<=b
    P=prime(n,b)
    root=next(t for g in range(2,P) if (t:=pow(g,(P-1)//n,P))!=1
              and all(pow(t,i,P)!=1 for i in range(1,n) if n%i==0))
    t=[pow(root,i,P) for i in range(n)];seen={pow(z,u,P) for z in t}
    for z in range(1,P):
        v=pow(z,u,P)
        if v not in seen:
            seen.add(v);t.append(z)
            if len(t)==b:break
    assert len(t)==b
    node=np.array([[pow(z,l,P) for l in range(u)] for z in t[:n]],dtype=np.int64)
    R1=np.zeros(u,dtype=np.int64);R1[1]=R1[-1]=1
    R2=np.zeros(u,dtype=np.int64);R2[2]=R2[-1]=1
    for d in range(1,P):
        R2[0]=d
        v1=node@R1%P;v2=node@R2%P
        if not np.all(v2):continue
        eta=np.array([-int(x)*pow(int(y),-1,P)%P for x,y in zip(v1,v2)])
        owned=np.concatenate((node,node*eta[:,None]),axis=1)%P
        if rank(owned,P)==n:break
    else:raise AssertionError("no R profile")
    # phi_p+phi_q = R1 values, complete by standard unit vectors.
    phi=np.zeros(n,dtype=np.int64);phi[0]=1
    basis=[phi,(v1-phi)%P]
    for j in range(n):
        e=np.zeros(n,dtype=np.int64);e[j]=1
        if rank([*basis,e],P)>len(basis):basis.append(e)
    assert len(basis)==n
    local=np.zeros((n+outside,N),dtype=np.int64)
    local[:n,:2*u]=owned
    local[n:2*n,:u]=-node
    local[n:2*n,2*u:2*u+n]=np.array(basis).T
    for j in range(outside-n):
        local[2*n+j,2*u+n+j]=1
    assert rank(local,P)==N-1
    candidate=np.concatenate((R1,R2,np.array([1,1]+[0]*(outside-2))))
    assert not np.any(local@candidate%P)
    # Actual normal constraints in the common graph coordinates
    # (R1,R2,Q1 column list,Q2 column list, ordinary c's) before spectrum specialization.
    evec=np.eye(E,dtype=np.int64)
    eta=np.r_[eta,1,2,0,np.zeros(b-n-3,dtype=np.int64)]
    x=[pow(z,u,P) for z in t]
    normals=[]
    for i in [p,q]:
        constraints=[evec[0]+eta[i]*evec[1],evec[2+i],evec[2+b+i],evec[2+b+o]-evec[0]]
        for j in range(b):
            if i!=j:
                constraints.append((x[i]-x[j])*evec[2+j]+(x[i]**2-x[j]**2)*evec[2+b+j])
        constraints.extend(evec[2+2*b:])
        K=null(constraints,P);assert len(K)==b-1
        normals.extend(K)
    assert rank(normals,P)==2*(b-1)
    # Fill ordinary c output polynomials independent of R profiles and both Q modes.
    v0=np.zeros(u,dtype=np.int64);v0[0]=1
    vh=np.zeros(u,dtype=np.int64);vh[-1]=1
    cb=[R1,R2,v0,vh]
    assert rank(cb,P)==4
    for j in range(u):
        if len(cb)==alpha:break
        e=np.zeros(u,dtype=np.int64);e[j]=1
        if rank([*cb,e],P)>len(cb):cb.append(e)
    assert len(cb)==alpha
    source=np.zeros((n,E),dtype=np.int64)
    source[:,:2]=(node@np.array(cb[:2]).T)%P
    for j in [p,q]:
        source[:,2+j]=(-1-x[j]*node[:,-1])%P
        source[:,2+b+j]=node[:,-1]
    if alpha>4:source[:,2+2*b:]=node@np.array(cb[4:]).T%P
    assert rank(np.concatenate((np.array(normals),source)),P)==E
    return a,u,n,b,N-1,E,P

if __name__=="__main__":
    rows=[exact(a,u) for a in range(5,14) for u in (a-1,a+2)]
    for row in rows:print(*row)
    print("blocks",len(rows),"source_rank_sum",sum(r[-3] for r in rows),
          "receiver_plus_source_rank_sum",sum(r[-2] for r in rows))

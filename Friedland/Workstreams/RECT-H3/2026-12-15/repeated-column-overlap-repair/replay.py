"""Standalone compact exact regression over F_1009; not a proof by computation."""
import numpy as np
P=1009
rng=np.random.default_rng(20261215)
def rand(*s): return rng.integers(0,P,s,dtype=np.int64)
def elimination(M):
    M=np.array(M,dtype=np.int64)%P; m,n=M.shape; r=0; piv=[]
    for j in range(n):
        if r==m: break
        nz=np.flatnonzero(M[r:,j])
        if not len(nz): continue
        k=r+int(nz[0]); M[[r,k]]=M[[k,r]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        c=M[:,j].copy(); c[r]=0
        M[:,j:]=(M[:,j:]-c[:,None]*M[r,j:])%P
        piv.append(j); r+=1
    return M,piv
def rank(M): return len(elimination(M)[1])
def kernel(M):
    M,p=elimination(M); n=M.shape[1]; f=[j for j in range(n) if j not in p]
    K=np.zeros((len(f),n),dtype=np.int64)
    if f:
        K[np.arange(len(f)),f]=1; K[:,p]=-M[:len(p),f].T%P
    return K
def tensor(x,y,z): return np.einsum('a,b,c->abc',x,y,z).reshape(-1)%P
def jac(A,B,d,points,extra):
    a,b,c=[np.eye(s,dtype=np.int64) for s in (A,B,d)]; rows=[]
    for x,y,z in points:
        rows.extend(tensor(e,y,z) for e in a)
        rows.extend(tensor(x,e,z) for e in b)
        rows.extend(tensor(x,y,e) for e in c)
    for x,y in extra: rows.extend(tensor(x,y,e) for e in c)
    return np.array(rows,dtype=np.int64)
def repeated(A,B,d,nu,h,donors):
    Y=np.eye(B,dtype=np.int64); base=[]; moved=[]; cross=[]; extra=[]
    for i,v in enumerate(nu):
        X,Z=rand(v,A),rand(v,d)
        for p in range(v):
            base.append((X[p],Y[i],Z[p]))
            moved.append((X[p],Y[i]+p*Y[donors[i]] if i in donors else Y[i],Z[p]))
        if i in donors:
            cross.extend(tensor(X[p],Y[donors[i]],Z[q]) for p in range(v) for q in range(v) if p!=q)
    for l in range(1,max(h)+1):
        active=[i for i in range(B) if h[i]>=l]; x=rand(A)
        for _ in range((sum(d-nu[i] for i in active)+d-1)//d):
            y=np.zeros(B,dtype=np.int64); y[active]=rand(len(active)); extra.append((x,y))
    J=jac(A,B,d,base,extra); before=rank(J); N=A*B*d
    assert rank(np.concatenate([J,np.array(cross).reshape(-1,N)]))==N
    assert rank(jac(A,B,d,moved,extra))==N
    print('repeated',A,B,d,sum(nu),len(extra),before,'->',N)
def planes(X,Z,k):
    n,A=X.shape; d=Z.shape[1]
    U=kernel(np.einsum('ia,iz->iaz',X,Z).reshape(n,A*d)); V=[]
    for i in range(k):
        L=np.concatenate([np.kron(X[i:i+1],np.eye(d,dtype=np.int64)),np.kron(np.eye(A,dtype=np.int64),Z[i:i+1])])
        V.append(kernel(L@U.T%P)@U%P)
    return U,V
def frame(A,d,K):
    L=A+d-2
    for E in [K*L//(K-1),K*L//(K-1)+1]:
        n=A*d-E; U,V=planes(rand(n,A),rand(n,d),K); p=E-L
        assert len(U)==E and all(len(v)==p for v in V)
        r=rank(np.concatenate(V)); assert r==min(K*p,E)
        print('frame',A,d,K,E,r)
def group(A,B,d,n):
    D=n-B; S=B-D; E=A*d-n; p=E-(A+d-2); g=min(A-2,d-2,E//p-2)
    assert g>=1 and S<=D*g
    X,Z=rand(n,A),rand(n,d); Y=np.eye(B,dtype=np.int64); U,V=planes(X,Z,n)
    base=[(X[i],Y[i],Z[i]) for i in range(S)]; moved=list(base)
    for j in range(D):
        i=S+2*j; rec=list(range(j*g,min((j+1)*g,S)))
        base.extend([(X[i],Y[S+j],Z[i]),(X[i+1],Y[S+j],Z[i+1])])
        moved.extend([base[-2],(X[i+1],Y[S+j]+sum((Y[s] for s in rec),np.zeros(B,dtype=np.int64)),Z[i+1])])
        assert rank(np.concatenate([V[i],V[i+1]]+[V[s] for s in rec]))==(2+len(rec))*p
    before=rank(jac(A,B,d,base,[])); after=rank(jac(A,B,d,moved,[]))
    assert before==A*B*d-S*p and after==A*B*d
    print('group',A,B,d,n,before,'->',after)
if __name__=='__main__':
    repeated(5,6,5,[1]+[2]*5,[0]*6,{1:0,2:0,3:0})
    repeated(5,5,5,[0,3,2,2,2],[2,0,1,1,1],{1:0})
    for A,d,K in [(4,5,3),(5,6,4),(6,6,5),(7,8,6),(8,9,7),(9,9,8),(10,11,9),(12,12,10)]: frame(A,d,K)
    group(5,12,6,18); group(5,11,5,15); group(6,18,6,24)

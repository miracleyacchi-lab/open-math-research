import numpy as np
from check_transfer import rank,nullspace
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def poly(roots,p):
    f=np.array([1],dtype=np.int64)
    for r in roots:f=np.convolve(f,np.array([-r,1],dtype=np.int64))%p
    return f
def radial(a,t,delta,p):
    h=a-1-delta;common=list(range(1,t+delta+1));extra=list(range(t+delta+1,t+delta+h+1))
    roots=common+extra[1:];S=roots[:a-1];T=roots[a-1:];pairs=[(poly(S,p),poly(T,p))]
    for i in range(len(S)):
        for j in range(len(T)):
            x=S.copy();y=T.copy();x[i],y[j]=y[j],x[i];pairs.append((poly(x,p),poly(y,p)))
    for j in range(1,h):
        roots=common+[z for i,z in enumerate(extra) if i!=j];pairs.append((poly(roots[:a-1],p),poly(roots[a-1:],p)))
    assert len(pairs)==(a-1)*t-delta
    assert rank(np.array([np.outer(x,y).ravel() for x,y in pairs]),p)==len(pairs)
    return pairs
def check(a,t,c,delta,m,L,p):
    n=(a-1)*t-delta;assert 0<=m<=min(n,L);E=t+delta;rad=radial(a,t,delta,p)
    if L<=c:Z=np.eye(c,dtype=np.int64)[:,:L]
    else:
        G=np.array([[pow(i+1,j,p) for j in range(L-c)] for i in range(L)],dtype=np.int64)
        Z=nullspace(G.T,p).T;assert Z.shape==(c,L) and not np.any(Z@G%p)
    cols=[];A,B,C=[np.eye(k,dtype=np.int64) for k in (a,t,c)]
    for x,y in rad:cols.extend(tensor(x,y,w) for w in C)
    for i in range(m):
        x,y=rad[i];z=Z[:,i];cols.extend(tensor(u,y,z) for u in A);cols.extend(tensor(x,v,z) for v in B)
    h=a-1-delta;alpha=list(range(3*(a+t),3*(a+t)+h));beta=list(range(4*(a+t),4*(a+t)+E))
    for i in range(m,L):
        slots=[beta[((i-m)*delta+j)%E] for j in range(delta)];x=poly(alpha+slots,p);z=Z[:,i];cols.extend(tensor(x,v,z) for v in B)
    M=np.array(cols,dtype=np.int64).T%p;rk=rank(M,p);defect=max(0,c*E-m*E-(L-m)*t)
    print((a,t,c,delta,m,L),p,M.shape,'defect',a*t*c-rk,'expected',defect,flush=True);assert a*t*c-rk==defect
if __name__=='__main__':
    for profile in [(4,5,8,2,0,6),(4,5,8,2,0,11),(4,5,8,2,0,12),(5,4,9,3,2,11),(5,4,9,3,3,10),(5,4,9,3,6,8),(6,4,7,4,0,10),(6,4,7,4,1,12),(7,3,8,5,4,10),(9,2,5,7,1,11),(4,3,5,0,0,5),(8,1,4,6,1,7)]:
        for p in (1013,1019):check(*profile,p)

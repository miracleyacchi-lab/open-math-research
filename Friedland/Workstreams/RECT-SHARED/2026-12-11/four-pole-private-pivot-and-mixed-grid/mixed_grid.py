"""Exact mixed-arm and original grid witnesses for the proved sufficient theorem."""
import numpy as np
from four_pole import rank,echelon

def nullspace(M,p):
    R,piv,k=echelon(M,p,True);nc=M.shape[1];free=[i for i in range(nc) if i not in set(piv)]
    B=np.zeros((nc,len(free)),dtype=np.int64)
    for j,i in enumerate(free):B[i,j]=1;B[piv,j]=-R[:k,i]%p
    return B
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def poly(roots,p):
    f=np.array([1],dtype=np.int64)
    for r in roots:f=np.convolve(f,np.array([-r,1],dtype=np.int64))%p
    return f
def radial(a,t,E,p):
    h=a+t-1-E;common=list(range(1,E+1));extra=list(range(E+1,E+h+1))
    roots=common+extra[1:];S=roots[:a-1];T=roots[a-1:];pairs=[(poly(S,p),poly(T,p))]
    for i in range(len(S)):
        for j in range(len(T)):
            x=S.copy();y=T.copy();x[i],y[j]=y[j],x[i];pairs.append((poly(x,p),poly(y,p)))
    for j in range(1,h):
        roots=common+[z for i,z in enumerate(extra) if i!=j];pairs.append((poly(roots[:a-1],p),poly(roots[a-1:],p)))
    assert len(pairs)==a*t-E
    assert rank(np.array([np.outer(x,y).ravel() for x,y in pairs]),p)==len(pairs)
    return pairs
def mixed(a,t,c,E,m,u,v,p):
    n=a*t-E;assert 0<=E<=a+t-2 and m<=n
    L=m+u+v;rad=radial(a,t,E,p)
    if L<=c:Z=np.eye(c,dtype=np.int64)[:,:L]
    else:
        G=np.array([[pow(i+1,j,p) for j in range(L-c)] for i in range(L)],dtype=np.int64)
        Z=nullspace(G.T,p).T;assert Z.shape==(c,L) and not np.any(Z@G%p)
    cols=[];A,B,C=[np.eye(k,dtype=np.int64) for k in (a,t,c)]
    for x,y in rad:cols.extend(tensor(x,y,w) for w in C)
    for i in range(m):
        x,y=rad[i];z=Z[:,i];cols.extend(tensor(aa,y,z) for aa in A);cols.extend(tensor(x,bb,z) for bb in B)
    h=a+t-1-E;alpha=list(range(3*(a+t),3*(a+t)+h));beta=list(range(4*(a+t),4*(a+t)+E))
    cursor=0
    for i in range(m,L):
        isB=i<m+u;degree=(a-1 if isB else t-1);deficit=max(0,degree-h)
        slots=[beta[(cursor+j)%E] for j in range(deficit)] if deficit else []
        cursor+=deficit
        x=poly(alpha[:min(degree,h)]+slots,p);z=Z[:,i]
        if isB:cols.extend(tensor(x,bb,z) for bb in B)
        else:cols.extend(tensor(aa,x,z) for aa in A)
    M=np.array(cols,dtype=np.int64).T%p
    expected=max(0,c*E-m*E-u*min(E,t)-v*min(E,a));got=a*t*c-rank(M,p)
    print('mixed', (a,t,c,E,m,u,v),p,M.shape,got,expected,flush=True);assert got==expected
def grid(a,b,c,P,Q,p):
    assert a%P==b%Q==0
    n=(P-1)*(Q-1)+1;E=P+Q-2;r=(a//P)*(b//Q)*n
    assert c*E<=n*(a+b-2) and r==(a*b*c+a+b+c-3)//(a+b+c-2)
    rng=np.random.default_rng(20261211+1009*a+101*b+c)
    AA,BB,CC=[np.eye(k,dtype=np.int64) for k in (a,b,c)];cols=[]
    for i in range(a//P):
        for j in range(b//Q):
            for _ in range(n):
                x=np.zeros(a,dtype=np.int64);y=np.zeros(b,dtype=np.int64)
                x[i*P:(i+1)*P]=rng.integers(1,1000,P,dtype=np.int64)
                y[j*Q:(j+1)*Q]=rng.integers(1,1000,Q,dtype=np.int64)
                z=rng.integers(1,1000,c,dtype=np.int64)
                cols.extend(tensor(xx,y,z) for xx in AA);cols.extend(tensor(x,yy,z) for yy in BB);cols.extend(tensor(x,y,zz) for zz in CC)
    M=np.array(cols,dtype=np.int64).T%p;rk=rank(M,p)
    print('grid',(a,b,c,P,Q,r),p,M.shape,rk,'/',a*b*c,flush=True);assert rk==a*b*c
if __name__=='__main__':
    for dims in [(2,2,5,2,1,2,1),(3,5,8,6,1,4,5),(3,5,9,4,0,5,8),(5,3,7,6,2,4,3),(4,7,9,9,0,4,5),(4,7,9,5,2,3,3),(4,7,9,2,3,1,1),(1,6,8,4,1,2,9),(5,1,6,3,1,8,2),(3,4,5,0,2,3,3)]:
        for p in (1009,1013):mixed(*dims,p)
    for dims in [(6,6,12,3,3),(6,9,16,3,3),(8,8,23,4,4)]:
        for p in (1009,1013):grid(*dims,p)

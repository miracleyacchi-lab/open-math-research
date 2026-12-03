import numpy as np
from experiment import rank

def null(M,p):
    M=np.array(M,dtype=np.int64).copy()%p;n,m=M.shape;k=0;piv=[]
    for j in range(m):
        v=np.flatnonzero(M[k:,j]);
        if not len(v):continue
        i=k+v[0];M[[k,i]]=M[[i,k]];M[k]=M[k]*pow(int(M[k,j]),-1,p)%p
        col=M[:,j].copy();col[k]=0;M=(M-col[:,None]*M[k])%p;piv.append(j);k+=1
        if k==n:break
    free=[j for j in range(m) if j not in piv];N=np.zeros((m,len(free)),dtype=np.int64)
    N[free,np.arange(len(free))]=1;N[piv,:]=-M[:k,free]%p
    return N

def poly(nodes,p):
    v=np.array([1],np.int64)
    for t in nodes:v=np.convolve(v,[-t,1])%p
    return v

def special(m,n,p):
    A=list(range(1,m+1));B=list(range(m+1,m+n+1));owner=[j%m for j in range(n)]
    edges=[(0,j) if owner[j]!=0 else (1,j) for j in range(1,n)]
    pts=[(set(),set())]+[({i},{j}) for i in range(m) for j in range(n) if owner[j]!=i]+[({owner[j],owner[l]},{j,l}) for j,l in edges]
    return [(poly([A[i] for i in range(m) if i not in I]+[B[j] for j in J],p),poly([A[i] for i in I]+[B[j] for j in range(n) if j not in J],p)) for I,J in pts]

def normals(pts,p):
    a,b=map(len,pts[0]);r=len(pts);W=np.stack([np.kron(x,y) for x,y in pts]);H=null(W,p);K=a*b-r
    assert H.shape[1]==K
    I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);N=[]
    for x,y in pts:
        tangent=np.stack([np.kron(e,y) for e in I]+[np.kron(x,e) for e in J])
        n=null(tangent@H%p,p);assert n.shape==(K,1)
        N.append(n[:,0])
    return np.stack(N)

def direct(pts,Z,p):
    a,b=map(len,pts[0]);c=Z.shape[1];I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K=np.eye(c,dtype=np.int64);cols=[]
    for (x,y),z in zip(pts,Z):
        cols.extend(np.kron(np.kron(e,y),z) for e in I)
        cols.extend(np.kron(np.kron(x,e),z) for e in J)
        cols.extend(np.kron(np.kron(x,y),e) for e in K)
    return rank(np.stack(cols),p)

if __name__=='__main__':
    count=0
    for p in (1009,1013):
        for m in range(4,9):
            for n in range(m,13):
                pts=special(m,n,p);N=normals(pts,p);actual=rank(N,p);assert actual==m+n+1,(m,n,p,actual);count+=1
    print('INDEPENDENT_LITERAL_NORMAL_SPAN',count,flush=True)
    for p in (1009,1013):
        for m,n in [(4,4),(4,5),(5,5),(5,7),(6,8),(7,9),(8,12)]:
            a,b=m+1,n+1;r=m*n;h=m+n;K=h+1
            rng=np.random.default_rng(20261203+p+100*m+n)
            pts=[(rng.integers(0,p,a,dtype=np.int64),rng.integers(0,p,b,dtype=np.int64)) for _ in range(r)]
            N=normals(pts,p);assert rank(N,p)==K
            for c in sorted({1,b,max(b,(r-1)*h//(h+2)+1),r*h//K,r*h//K+1,r-1,r,r+1}):
                if c>=r:actual=r*h;Z=rng.integers(0,p,(r,c),dtype=np.int64);assert rank(Z,p)==r
                else:
                    Z=rng.integers(0,p,(r,c),dtype=np.int64);G=null(Z.T,p);k=r-c;assert G.shape==(r,k)
                    R=np.stack([np.kron(g,nv) for g,nv in zip(G,N)]);actual=r*h-K*k+rank(R,p)
                expected=min(r*h,c*K);assert actual==expected,(m,n,c,p,actual,expected)
                print('GALE',p,a,b,c,r,r*c+actual, min(a*b*c,r*(a+b+c-2)),flush=True)
                if (m,n,c) in [(4,4,13),(4,5,18),(5,5,22)]:
                    rr=direct(pts,Z,p);assert rr==r*c+actual
                    print('DIRECT_FULL_JACOBIAN',p,a,b,c,rr,flush=True)

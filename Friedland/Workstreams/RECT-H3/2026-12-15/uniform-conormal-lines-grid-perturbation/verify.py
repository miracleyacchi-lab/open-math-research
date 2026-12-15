"""Exact finite-field regression for grid and donor-pair proof; not the universal proof."""
import numpy as np
from itertools import combinations
P=1000003
rng=np.random.default_rng(20261215)

def rref(M):
    M=np.array(M,dtype=np.int64,copy=True)%P
    h,w=M.shape; piv=[]; r=0
    for c in range(w):
        if r==h: break
        ii=np.flatnonzero(M[r:,c])
        if not len(ii): continue
        i=r+ii[0]; M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        coeff=M[:,c].copy();coeff[r]=0
        M=(M-coeff[:,None]*M[r])%P
        piv.append(c);r+=1
    return M,piv

def rank(M):return len(rref(M)[1])
def null(M):
    R,piv=rref(M); w=R.shape[1]; free=[i for i in range(w) if i not in piv]
    B=np.zeros((len(free),w),dtype=np.int64)
    for k,j in enumerate(free):
        B[k,j]=1; B[k,piv]=-R[:len(piv),j]%P
    return B

def factors(l,m,mode):
    aa=rng.integers(1,P,(l,m));bb=rng.integers(1,P,(l,m))
    xs=[];zs=[]
    for i in range(l):
        for j in range(m):
            x=np.zeros(l+1,dtype=np.int64);z=np.zeros(m+1,dtype=np.int64)
            x[i]=1;z[j]=1;x[-1]=aa[i,j];z[-1]=bb[i,j]
            if mode=='row' and i==0 and j<m//2:x[1]=1
            if mode=='square' and i==0 and j==0:x[1]=1;z[1]=1
            xs.append(x);zs.append(z)
    return np.array(xs),np.array(zs)

def conormal(X,Z):
    n,a=X.shape;_,b=Z.shape
    U=null(np.einsum('ni,nj->nij',X,Z).reshape(n,a*b))
    F=U.reshape(len(U),a,b); V=[]
    for x,z in zip(X,Z):
        C=np.concatenate([np.einsum('i,kij->jk',x,F),np.einsum('j,kij->ik',z,F)],axis=0)%P
        v=null(C); assert len(v)==1, (a,b,len(v))
        V.append(v[0])
    return U,np.array(V)

for l,m in [(3,3),(4,4),(6,6),(3,4),(3,5),(3,12),(3,19),(4,11),(5,18),(7,20)]:
    U,V=conormal(*factors(l,m,'base'));E=l+m+1
    expected=min(l,m-1)+min(m,l-1)+1
    assert rank(V)==expected,(l,m,rank(V),expected)
    U,V=conormal(*factors(l,m,'square' if l==m else 'row'))
    assert rank(V)==E,(l,m,rank(V),E)
    print(f'grid {l+1}x{m+1}: base {expected}, perturbed {E}/{E}')

# Generic labelled normals: all E-subsets for the 4x4 case.
for a,b in [(4,4),(4,7),(5,9),(6,6)]:
    n=(a-1)*(b-1); X=rng.integers(1,P,(n,a)); Z=rng.integers(1,P,(n,b))
    U,V=conormal(X,Z);E=a+b-1
    sets=list(combinations(range(n),E)) if a==b==4 else [rng.choice(n,E,replace=False) for _ in range(12)]
    assert all(rank(V[list(J)])==E for J in sets)
    print(f'generic {a}x{b}: {len(sets)} full-rank E-subsets')

# Full original tangent quotient: each coordinate donor has two marks;
# one of its two middle factors also has receiver entries.
def global_case(a,b,c):
    L=a+b-2;n=(a-1)*(b-1);E=L+1;D=n-c;S=2*c-n
    assert (a*b*c+L+c-1)//(L+c)==n and 0<=S<=D*(E-2)
    X=rng.integers(1,P,(n,a));Z=rng.integers(1,P,(n,b));U,V=conormal(X,Z)
    Ys=np.zeros((n,c),dtype=np.int64)
    for j in range(D):Ys[2*j:2*j+2,j]=1
    for i in range(S):
        Ys[2*D+i,D+i]=1
        Ys[2*(i//(E-2)),D+i]=1
    assert len(U)==E
    # R_i = annihilator of V_i in quotient W; check actual projected arms
    F=U.reshape(E,a,b); blocks=[]
    for x,z,y in zip(X,Z,Ys):
        arms=np.concatenate([np.einsum('i,kij->jk',x,F),np.einsum('j,kij->ik',z,F)],axis=0)%P
        R,piv=rref(arms); assert len(piv)==L
        blocks.append(np.einsum('ik,j->ikj',R[:L],y).reshape(L,E*c))
    M=np.concatenate(blocks,axis=0)
    assert rank(M)==E*c
    print(f'global {a}x{b}x{c}: r={n}, quotient {E*c}/{E*c}, full {a*b*c}/{a*b*c}')

for a,b in [(4,4),(4,8),(5,5),(5,10),(6,8)]:
    L=a+b-2;n=(a-1)*(b-1)
    lo=max(b+1,(n-1)*L//(L+2)+1);hi=min(n-1,n*L//(L+1))
    for c in sorted({lo,hi}):
        if lo<=c<=hi:global_case(a,b,c)

# Integer boundaries for all c (independent of rank computation).
count=0;formats=0
for a in range(4,51):
    for b in range(a,51):
        L=a+b-2;n=(a-1)*(b-1);lo=max(b+1,(n-1)*L//(L+2)+1);hi=min(n-1,n*L//(L+1))
        for c in range(b+1,n):
            r=(a*b*c+L+c-1)//(L+c)
            assert (r==n)==(lo<=c<=hi)
            if r==n:
                assert 0<=2*c-n<=(n-c)*(L-1)
                count+=1
            formats+=1
print(f'arithmetic audit: {count} p=1 triples / {formats} strict H3 triples (4<=a<=b<=50)')

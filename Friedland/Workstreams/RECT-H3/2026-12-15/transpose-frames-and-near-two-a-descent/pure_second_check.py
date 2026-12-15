"""Literal local quotient certificate, not a whole H3 rank calculation."""
import itertools
p=1009
b,D,m=18,5,4
delta=D-2
owner=[(2*i,2*i+1) for i in range(m)]
sets=[]
unused=set(range(b))
for u,v in owner:
    S=sorted(unused-{u,v})[:delta]
    assert len(S)==delta
    sets.append(S)
    unused-=set(S)
Y=[[pow(x,k,p) for k in range(D)] for x in range(1,b+1)]
def kbasis(mtx,n):
    A=[list(row) for row in mtx]
    piv=[]
    r=0
    for j in range(n):
        pos=next((q for q in range(r,len(A)) if A[q][j]%p),None)
        if pos is None: continue
        A[r],A[pos]=A[pos],A[r]
        t=pow(A[r][j],-1,p)
        A[r]=[t*x%p for x in A[r]]
        for q in range(len(A)):
            if q!=r:
                z=A[q][j]
                A[q]=[(x-z*y)%p for x,y in zip(A[q],A[r])]
        piv.append(j)
        r+=1
    out=[]
    for j in range(n):
        if j in piv:continue
        v=[0]*n;v[j]=1
        for i,l in enumerate(piv):v[l]=-A[i][j]%p
        out.append(v)
    return r,out
def unit(n,k):
    return [int(i==k) for i in range(n)]
extra=[[Y[l][j] for l in range(b)]+[0]*b for j in range(D)]
recv=[unit(2*b,b+l) for l in range(b) if l!=2*m]
reps=[]
for (u,v),S in zip(owner,sets):
    _,co=kbasis([Y[u],Y[v]],D)
    assert len(co)==delta
    for k in co:
        y=[sum(x*z for x,z in zip(row,k))%p for row in Y]
        assert y[u]==y[v]==0
        reps.append([y[l] if l in S else 0 for l in range(b)]+y)
for family in itertools.combinations(range(b),D):
    assert kbasis([Y[j] for j in family],D)[0]==D
rank,_=kbasis(extra+recv+reps,2*b)
assert rank==D+(b-1)+m*delta
print("GF",p,"literal local quotient:",rank,"/",D+(b-1)+m*delta,"ambient",2*b,"four 3D donor spaces")

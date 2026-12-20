"""Exact auxiliary rank checks for the six-plane core."""
P=1009
def elim(A):
    A=[row[:] for row in A]
    piv=[]
    for j in range(len(A[0])):
        i=len(piv)
        h=next((l for l in range(i,len(A)) if A[l][j]),None)
        if h is None:continue
        A[i],A[h]=A[h],A[i]
        t=pow(A[i][j],-1,P)
        A[i]=[t*x%P for x in A[i]]
        for l in range(len(A)):
            if l!=i and A[l][j]:
                d=A[l][j]
                A[l]=[(x-d*y)%P for x,y in zip(A[l],A[i])]
        piv.append(j)
    return A,piv
def null(A):
    M,piv=elim(A)
    n=len(A[0])
    out=[]
    for f in range(n):
        if f in piv:continue
        q=[int(j==f) for j in range(n)]
        for i,j in enumerate(piv):q[j]=-M[i][f]%P
        assert all(dot(q,r)==0 for r in A)
        out.append(q)
    return out
def dot(x,y):
    assert len(x)==len(y)
    return sum(u*v for u,v in zip(x,y))%P
def rank(A):return len(elim(A)[1])
def unit(n,i):return [int(i==j) for j in range(n)]
def tensor(x,y):return [u*v%P for u in x for v in y]
def stream(z=1):
    while True:
        z=z*48271%2147483647
        yield z%P
def draw(G,n):return [next(G) for _ in range(n)]
def reserve():
    G=stream()
    A=[unit(48,7*i) for i in range(6)]
    for _ in range(24):
        A.append(tensor(draw(G,7)+[1],draw(G,6)))
    assert rank(A)==30
    H=[]
    for i in range(6):
        T=[unit(48,j) for j in range(48) if j//6==i or j%6==i]
        H.append(null(A+T))
        assert len(H[-1])==6
    assert rank(sum(H[:3],[]))==rank(sum(H[3:],[]))==18
    print("reserve rank=30 augmented=42x6 dual batches=18,18")
def offdiag():
    G=stream()
    X=[draw(G,7) for _ in range(5)]
    assert rank(X)==5
    T=[tensor(draw(G,7),draw(G,2)) for _ in range(9)]
    F=null(T)
    assert len(F)==5
    def image(x,v):
        return [dot(row,tensor(x,unit(2,v))) for row in F]
    A=[tensor(unit(5,h),image(X[h],v)) for h in range(5) for v in range(2)]
    A.extend(tensor([x[6] for x in X],unit(5,j)) for j in range(5))
    A.extend(tensor([x[i] for x in X],image(unit(7,i),v)) for i in range(6) for v in range(2))
    assert rank(A)==25
    print("offdiag 1->2: source=5 target=9 equations=27 rank=25")
if __name__=="__main__":
    reserve()
    offdiag()

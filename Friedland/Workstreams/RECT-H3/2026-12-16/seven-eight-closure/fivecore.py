"""Exact auxiliary rank checks for the five-plane core."""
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
def block(G,n,h):
    rows=[(draw(G,6),draw(G,n)) for i in range(6*n-h)]
    F=null([tensor(x,y) for x,y in rows])
    assert len(F)==h
    return rows,F
def trial(s,t,same=False):
    G=stream()
    R,S=block(G,*s)
    T,F=(R,S) if same else block(G,*t)
    n,q=s
    m,h=t
    r=len(R)
    def im(x,y):
        return [dot(row,tensor(x,y)) for row in F]
    L=[[im(unit(6,i),unit(m,v)) for v in range(m)] for i in range(6)]
    assert all(rank(l)==m for l in L[:5])
    M=[tensor(unit(r,j),im(x,unit(m,v))) for j,(x,y) in enumerate(R) for v in range(m)]
    if same:
        M.extend(tensor(unit(r,j),im(unit(6,i),y)) for j,(x,y) in enumerate(R) for i in range(6))
    for u in range(n):
        M.extend(tensor([x[5]*y[u]%P for x,y in R],unit(h,z)) for z in range(h))
        for i in range(5):
            M.extend(tensor([x[i]*y[u]%P for x,y in R],L[i][v]) for v in range(m))
    print("same" if same else "off",s,t,len(M),rank(M),r*h)
    assert rank(M)==r*h
def main():
    A,B,C=(1,2),(2,5),(1,3)
    for s in (A,B,C):
        trial(s,s,True)
        for t in (A,B,C):
            if (s,t) in ((A,C),(C,A)):continue
            trial(s,t)
if __name__=="__main__":main()

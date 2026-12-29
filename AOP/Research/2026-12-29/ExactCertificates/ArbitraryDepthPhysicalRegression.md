# Finite exact replay examples of the arbitrary-d physical construction

This standalone Python companion uses seed 901 and ordinary modular elimination over F_251. The same RNG, marks and modular rank path were executed in JavaScript. No computation over a width family is needed in the proof; these examples audit actual physical ε=1 marks, independent pure point ranks, exact local tangent dimensions, and full global Jacobian ranks. Program below is a direct language port of that replay.

Results:
- a=4, b=14, d=5, r=35, q=21, L=16. c=26,27 quotient ranks 546,560 and affine ranks 1456,1505, both expected.
- a=5, b=8, d=1, r=28, q=12, L=11. c=25,26 quotient ranks 300,308 and affine ranks 1000,1036, both expected.

~~~python
F=251
inv=[0]+[pow(x,-1,F) for x in range(1,F)]

def rr(A,n):
    R=[[x%F for x in row] for row in A]
    piv=[]; h=0
    for j in range(n):
        k=next((k for k in range(h,len(R)) if R[k][j]),None)
        if k is None:
            continue
        R[k],R[h]=R[h],R[k]
        z=inv[R[h][j]]
        for s in range(j,n): R[h][s]=R[h][s]*z%F
        for k in range(len(R)):
            if k!=h and R[k][j]:
                x=R[k][j]
                for s in range(j,n): R[k][s]=(R[k][s]-x*R[h][s])%F
        piv.append(j); h+=1
        if h==len(R): break
    return R,piv

def ns(A,n):
    R,piv=rr(A,n)
    V=[]
    for j in range(n):
        if j in piv: continue
        u=[0]*n
        u[j]=1
        for i,k in enumerate(piv): u[k]=(-R[i][j])%F
        V.append(u)
    return V

def rng(seed):
    while True:
        seed=(1664525*seed+1013904223)%2**32
        yield (seed>>8)%F

def tensor(x,y): return [a*b%F for a in x for b in y]
def dot(x,y): return sum(a*b for a,b in zip(x,y))%F
def std(n): return [[int(i==j) for j in range(n)] for i in range(n)]

def verify(a,d,m,expected):
    p=a-2; H=p+d; b=m*H
    ran=rng(901)
    def v(n): return [next(ran) for _ in range(n)]
    I=std(b); J=std(a); points=[]
    for l in range(H):
        L=[v(a) for _ in range(m)]
        K=[v(a) for _ in range(m)]
        for j in range(m):
            Q=ns([L[j],K[j]],a)
            assert len(Q)==p
            for k,x in enumerate(Q): points.append((l,j,k,x,I[l*m+j],[0]*b))
        for j in range(m-1):
            Q=ns([L[j],K[j+1]],a); s=v(len(Q))
            x=[sum(w[i]*u for w,u in zip(Q,s))%F for i in range(a)]
            w=dot(K[j],x); u=dot(L[j+1],x)
            assert w and u and len(Q)==p
            y=[0]*b; y[l*m+j]=u; y[l*m+j+1]=(-w)%F
            points.append((l,j,-1,x,y,[0]*b))
    for l,j,k,x,y,z in points:
        if k>0:
            h=(l+k)%H
            for j in range(m): z[h*m+j]=next(ran)
        elif k<0:
            for o in range(1,p):
                h=(l+o)%H
                for j in range(m): z[h*m+j]=next(ran)
    def add(y,z): return [(a+b)%F for a,b in zip(y,z)]
    W0=[tensor(x,y) for l,j,k,x,y,z in points]
    W1=[tensor(x,add(y,z)) for l,j,k,x,y,z in points]
    Q0=ns(W0,a*b); Q1=ns(W1,a*b)
    r=len(points); L=a+b-2; q=a*b-r
    assert len(Q0)==len(Q1)==q
    U=[]
    for l,j,k,x,y,z in points:
        w=add(y,z)
        G=[tensor(x,e) for e in I]+[tensor(e,w) for e in J]
        D,piv=rr([[dot(x,s) for s in Q1] for x in G],q)
        assert len(piv)==L
        U.append(D[:L])
    results=[]
    for c in [r*L//q,(r*L+q-1)//q]:
        W=[v(c) for _ in range(r)]
        rows=[tensor(t,w) for w,space in zip(W,U) for t in space]
        k=len(rr(rows,c*q)[1])
        real=k+r*c
        assert real==min(a*b*c,r*(a+b+c-2))
        results.append((c,k,real))
    assert results==expected
    print(a,b,d,r,results)

verify(4,5,2,[(26,546,1456),(27,560,1505)])
verify(5,1,2,[(25,300,1000),(26,308,1036)])
~~~

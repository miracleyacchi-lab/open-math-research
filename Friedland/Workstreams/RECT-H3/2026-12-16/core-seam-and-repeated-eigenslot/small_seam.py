#!/usr/bin/env python3
"""Two fixed scalar quotients and the exhaustive *necessary-condition* sieve.
No external dependencies.  Run without -O (assertions are part of the check).
"""
if not __debug__:
    raise RuntimeError("assertions required")
P=1009

def rref(rows):
    A=[row.copy() for row in rows]
    n=len(A[0])
    pivots=[]
    free=[]
    for j in range(n):
        i=len(pivots)
        q=next((q for q in range(i,len(A)) if A[q][j]%P),None)
        if q is None:
            free.append(j)
            continue
        A[q],A[i]=A[i],A[q]
        v=pow(A[i][j],-1,P)
        A[i]=[(x*v)%P for x in A[i]]
        for q in range(len(A)):
            if q!=i and A[q][j]%P:
                v=A[q][j]%P
                A[q]=[(x-v*y)%P for x,y in zip(A[q],A[i])]
        pivots.append(j)
    basis=[]
    for col in free:
        v=[0]*n
        v[col]=1
        for i,j in enumerate(pivots):
            v[j]=(-A[i][col])%P
        assert all(sum(x*y for x,y in zip(v,r))%P==0 for r in rows)
        basis.append(v)
    return pivots,free,basis

def quotient(a):
    n=a*a
    def unit(i):
        return [int(j==i) for j in range(n)]
    rows=[unit(i*a+i) for i in range(a)]
    z=1
    def draw():
        nonlocal z
        z=48271*z%2147483647
        return z%P
    for _ in range(a*(a-3)):
        x=[draw() for _ in range(a)]
        y=[draw() for _ in range(a)]
        assert x[0]%P and sum(x[1:])%P
        rows.append([u*v%P for u in x for v in y])
    rank=len(rref(rows)[0])
    assert rank==n-2*a
    free=[]
    null=[]
    for i in range(a):
        M=rows+[unit(i*a+j) for j in range(a)]+[unit(j*a+i) for j in range(a)]
        piv,fr,ker=rref(M)
        assert len(piv)==n-2
        free.append(fr)
        null+=ker
    piv=rref(null)[0]
    assert free==({5:[[22,23]]*2+[[21,23],[21,22],[16,17]],
                  6:[[33,34]]*3+[[32,34],[32,33],[26,27]]}[a])
    assert piv==({5:[1,2,3,4,5,7,8,9,10,11],
                 6:[1,2,3,4,5,6,8,9,10,11,12,13]}[a])
    print("auxiliary",a,"rank",rank,"free",free,"joint pivots",piv)

def sieve(a,bmin):
    triples=passed_movement=survivors=0
    for b in range(bmin,100):
        L=b+a-2
        for E in range(3*b//2+1,2*b+1):
            d=E-b
            if a==5 or d>=24:
                assert d>=a*(a-2)
                assert a*(a-3)<=d-a<=b-a
            else:
                assert b-6>=20 and 5*(b-d-2)>=b-6 and 0<d-4<=b-6
            r=a*b-E
            for c in range(max(L+1,L*(r-1)//(E+1)+1),min((a-1)*(b-1)-1,L*r//E)+1):
                assert (a*b*c+L+c-1)//(L+c)==r
                triples+=1
                sigma=r*L-c*E
                N=2*a-3
                # C0 is b^2 times the C of (6).
                C0=(a-2)*r+N*b
                for w in range(1,L):
                    if (c-b)*d>=C0:
                        kmax=w*r//(r-N)
                        if (a-3)*(b-kmax)*b>=C0+(c-b)*(b-d):
                            continue
                        if (a-2)*b>c and ((a-2)*b-c)*d*(b-kmax)>=C0*b:
                            continue
                    for g in range(1,E-L+1):
                        p=w+g
                        H=E-p
                        if (c-w)*H>(r-w)*(L-w)-1-sigma:
                            continue
                        passed_movement+=1
                        if a*(L-w)*g+max(0,1+r*w-c*p)<=p*H:
                            survivors+=1
    print("sieve",a,"triples",triples,"pairs after movement",passed_movement,"survivors",survivors)
    assert (triples,passed_movement,survivors)=={5:(3565,1030828,0),6:(4727,1281435,0)}[a]

if __name__=="__main__":
    for a in (5,6):
        quotient(a)
    sieve(5,41)
    sieve(6,31)
    print("PASS")

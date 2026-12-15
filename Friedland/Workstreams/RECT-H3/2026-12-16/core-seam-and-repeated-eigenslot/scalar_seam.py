"""Exact 7 x 6 scalar auxiliary quotient for the split scalar reserve."""
P=1009
z=1
def out():
    global z
    z=z*48271%2147483647
    return z%P
def unit(j):
    return [int(j==i) for i in range(42)]
def elim(A):
    M=[v[:] for v in A]
    piv=[]
    for j in range(42):
        i=len(piv)
        t=next((t for t in range(i,len(M)) if M[t][j]),None)
        if t is None:
            continue
        M[i],M[t]=M[t],M[i]
        a=pow(M[i][j],-1,P)
        M[i]=[a*x%P for x in M[i]]
        for h in range(len(M)):
            if h!=i:
                d=M[h][j]
                M[h]=[(x-d*y)%P for x,y in zip(M[h],M[i])]
        piv.append(j)
    return M,piv
A=[unit(i*7) for i in range(6)]
for _ in range(24):
    x=[out() for _ in range(6)]+[1]
    y=[out() for _ in range(6)]
    A.append([u*v%P for u in x for v in y])
assert len(elim(A)[1])==30
null=[]
free=[]
for i in range(6):
    T=[unit(j) for j in range(42) if j//6==i or j%6==i]
    M,piv=elim(A+T)
    assert len(piv)==41
    f,=set(range(42))-set(piv)
    free.append(f)
    q=unit(f)
    for h,j in enumerate(piv):
        q[j]=-M[h][f]%P
    assert all(sum(u*v for u,v in zip(q,row))%P==0 for row in A+T)
    null.append(q)
assert free==[41]*5+[40] and elim(null)[1]==[1,2,3,4,5,8]
print("MOD=1009 RANK=30 AUGMENTED=41x6 FREE=", free, "PIVOTS=",elim(null)[1])

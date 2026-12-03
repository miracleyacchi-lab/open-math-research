from verify import *
from sympy import Matrix

# Verify the rational structural explanation of a complete first-order failure.
a,b,c=5,8,9;r=expected(a,b,c)
a1,b1,g1=weights(a,b,c,r)
assert all(x%2==0 for x in g1)
B=blocks(a,b,c,r);C=[];K=[]
for t,(T,M) in enumerate(B):
    mm=Matrix(M.tolist());ks=mm.nullspace();ls=mm.T.nullspace()
    assert len(ks)==1 and len(ls)==3
    for H in ks:
        for k in range(c):
            for h in range(2):
                assert sum(H[i] for i,(x,y,z) in enumerate(T) if z==k and a1[x]%2==h)==0
    # Two residue relations and a sum of all x rows minus all z rows.
    rows=[]
    for h in range(2):
        rows.append([int(x%2==h) for x in a1]+[-int((t-y)%2==h) for y in b1]+[0]*c)
    rows.append([1]*a+[0]*b+[-1]*c)
    L=Matrix(rows);assert L.rank()==3 and L*mm==Matrix.zeros(3,len(T))
    C.append(L);K.append(ks[0])
# Direct rational projected derivative for every source, target, and coordinate.
checks=0
for t,(T,M) in enumerate(B):
    MM=Matrix(M.tolist());H=K[t]
    for u in range(r):
        for l in range(a+b+c):
            col=Matrix([H[i] if l in (x,a+y,a+b+z) else 0 for i,(x,y,z) in enumerate(T)])
            assert C[u]*MM*col==Matrix.zeros(3,1)
            checks+=1
print('EXACT_Q_ALL_FIRST_ORDER_ZERO',dict(format=(a,b,c),r=r,blocks=r,initial_corank=r,basis_direction_checks=checks))

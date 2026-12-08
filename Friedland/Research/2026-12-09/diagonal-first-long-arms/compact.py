from itertools import product
from sympy import Matrix

w=[(1,0),(0,1),(1,1)]
x=[(1,0,0),(0,1,0),(0,0,1)]
y=[(6,2,9),(9,0,1),(1,1,5)]
e=[(1,0),(0,1)]
ijk=list(product(range(3),range(2),range(2)))
cols=[[a[i]*b[j]*c[k] for i,j,k in ijk] for a,b in zip(x,w) for c in e]
cols += [[a[i]*c[j]*b[k] for i,j,k in ijk] for a,b in zip(y,w) for c in e]
assert Matrix(cols).T.det()==378
ls=[(0,1),(1,0),(1,-1)]
xs=[(1,1,0),(0,1,1),(1,0,1)]
ws=[(2,3),(5,7),(11,14)]
M=[]
for x,w in zip(xs,ws):
    for j in range(2):
        M.append([x[i]*ls[i][j]*sum(ls[i][k]*w[k] for k in range(2)) for i in range(3)]+[x[i]*ls[i][j] for i in range(3)])
assert Matrix(M).det()==-33
n=0
for a in range(9,258):
    for m in range(a,1025):
        d=a+2*m-2
        r=(a*m*m+d-1)//d
        p=m//2;q=m-p
        assert 2*r>=a*(q+1) and r<=a*p*q
        sigma=r*d-a*m*m
        assert r*d-a*(p*p+q*q)-r==2*a*p*q-r+sigma
        n+=1
print('integer determinants 378,-33; balanced arithmetic profiles',n)

import itertools as it
import sympy as S
Y=((1,0),(0,1),(1,1)); V=((0,1),(1,0),(1,-1))
def X(n,t): return S.eye(n)+t*S.ones(n)
def cross(n,t,s):
    A=X(n,t); B=X(n,s); cols=[]
    for k in range(n):
        for c in range(2):
            cols.append([A[i,k]*Y[k][b]*int(c==j) for i,b,j in it.product(range(n),range(2),range(2))])
    for k in range(n):
        for b in range(2):
            cols.append([B[i,k]*int(b==j)*Y[k][c] for i,j,c in it.product(range(n),range(2),range(2))])
    return S.Matrix.hstack(*map(S.Matrix,cols))
z,t,s=S.symbols('z t s')
Q11,Q12,Q21,Q22,Q31,Q32=Q=S.symbols('Q11 Q12 Q21 Q22 Q31 Q32')
D=z*(2+3*z); L=(1+z)*(Q31-Q21)+z*Q11; R=(1+z)*(Q32+Q12)-z*Q22
p=((1+2*z)*R-(1+z)*L)/D; q=((1+z)*R-(1+2*z)*L)/D
P=((Q21/z-p,(Q11-z*q)/(1+z)),((Q22-z*p)/(1+z),Q12/z-q),(p,q))
obs=[sum((int(i==j)+z)*sum(V[i][b]*P[j][b] for b in range(2))*Y[j][c] for j in range(3)) for i in range(3) for c in range(2)]
assert all(S.cancel(a-b)==0 for a,b in zip(obs,Q))
for n,expected in ((2,-(s-t)**2*(1+s+t)**2),(3,-(s-t)**3*(2+3*s+3*t))):
    assert S.expand(cross(n,t,s).det(method='domain-ge')-expected)==0
    assert all(S.cancel(w)==0 for w in X(n,t)*X(n,(s-t)/(1+n*t))-X(n,s))
    assert all(S.cancel(w)==0 for w in X(n,t)*X(n,-t/(1+n*t))-S.eye(n))
print('symbolic local identities PASS')

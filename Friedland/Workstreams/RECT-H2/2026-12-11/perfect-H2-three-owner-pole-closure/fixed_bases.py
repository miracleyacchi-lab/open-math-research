"""All four finite premises of the symbolic three-owner induction; stdlib only."""
from fractions import Fraction as Q
from seed2 import build, det_mod

def base_matrix(n):
    k=n-1; x=list(range(1,n+1)); y=[a*a+2 for a in x]
    S=x[:3]; T=y[:3]; u=[20,23,27]; v=list(range(12,12+k))
    pairs=[(a,b) for a in range(n) for b in range(3) if not (a==b and a<3)]
    return [[(i+1)**(a+1)*(j+2)**(b+1)*(-Q(x[a]*y[a]*(v[j]-S[b]),v[j]-x[a])+Q(T[b]*S[b]*(u[i]-y[a]),u[i]-T[b])) for a,b in pairs] for i in range(3) for j in range(k)]

def determinant(M):
    A=[[Q(a) for a in row] for row in M]; n=len(A); D=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return Q(0)
        if i!=j:A[j],A[i]=A[i],A[j];D=-D
        v=A[j][j];D*=v
        for i in range(j+1,n):
            z=A[i][j]/v
            if z:
                for k in range(j,n):A[i][k]-=z*A[j][k]
    return D

if __name__=='__main__':
    expected=[Q(-862548963453590338188,2519825),Q(36185534139617040990369324936642048,2784406625),Q(-3249333852788105467715604906672868491264,111487641265)]
    for n,D in zip((3,4,5),expected):
        got=determinant(base_matrix(n));assert got==D and got!=0
        print('punctured base',n,'det',got)
    for p,D in ((1009,353),(1013,988)):
        got=det_mod(build(),p);assert got==D
        print('h=2',p,'det',got)

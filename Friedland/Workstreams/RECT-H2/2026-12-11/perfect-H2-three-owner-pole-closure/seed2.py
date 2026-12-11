"""Literal fixed 105x105 integer minor, three owners in 7 x 3 x 5."""
from fractions import Fraction
from math import gcd

# No rank-dependent parameter selection: these are the original fixed factors
# from the retained three_owned.py seed at p=1009.
X = [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [1, 727, 552, 612, 686, 849, 987], [411, 930, 904, 35, 461, 633, 575], [424, 553, 977, 599, 347, 382, 145], [690, 13, 891, 924, 737, 123, 227], [849, 735, 734, 258, 505, 59, 555], [182, 94, 560, 693, 429, 294, 883], [997, 182, 856, 438, 931, 941, 408], [309, 688, 211, 756, 293, 45, 272], [619, 538, 823, 845, 258, 299, 706]]
Y = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [70, 879, 37], [691, 470, 277], [251, 575, 354], [221, 221, 763], [615, 608, 15], [519, 613, 885], [35, 583, 80], [386, 423, 1001], [56, 718, 939]]
Z = [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]
U = [[965, 157, 846], [147, 57, 991], [989, 2, 350]]
V = [[417, 502, 283, 64, 798], [702, 599, 571, 834, 915], [884, 604, 440, 480, 139]]

def coordinate(n,i):return [int(j==i) for j in range(n)]
def tensor(a,b,c):return [i*j*k for i in a for j in b for k in c]
def build():
    e,t=7,5
    cols=[]
    for a,b in zip(X,Y):
        for j in range(t):cols.append(tensor(a,b,coordinate(t,j)))
    for i in range(3):
        for j in range(e):
            if i!=j:cols.append(tensor(coordinate(e,j),Y[i],Z[i]))
        for j in range(3):
            if i!=j:cols.append(tensor(X[i],coordinate(3,j),Z[i]))
    for b,c in zip(U,V):
        for j in range(e):cols.append(tensor(coordinate(e,j),b,c))
    assert len(cols)==105 and all(len(col)==105 for col in cols)
    return [list(r) for r in zip(*cols)]
def det_mod(M,p):
    A=[[a%p for a in row] for row in M];n=len(A);d=1
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return 0
        if i!=j:A[j],A[i]=A[i],A[j];d=-d
        v=A[j][j];d=d*v%p;iv=pow(v,-1,p)
        for i in range(j+1,n):
            if A[i][j]:
                t=A[i][j]*iv%p
                for k in range(j,n):A[i][k]=(A[i][k]-t*A[j][k])%p
    return d%p
if __name__=='__main__':
    for p in (1009,1013):
        d=det_mod(build(),p);print('h=2 fixed minor, p=',p,'det=',d);assert d

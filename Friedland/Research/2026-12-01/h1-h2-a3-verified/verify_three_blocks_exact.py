#!/usr/bin/env python3
"""Independent, from-literal, SymPy integer determinant certification of tiny four minors."""
from sympy import Matrix
# Fixed, displayed triples; independently of the generating search program.
A_X=[[3,3,2],[2,1,2],[3,0,1]]
A_Y=[[1,0],[0,3],[1,3]]
A_Z=[[2,0],[1,1],[3,2]]
B_X=[[2,0,3],[1,3,2],[3,2,3]]
B_Y=[[3,0],[1,3],[3,3]]
B_Z=[[1,1],[1,3],[2,3]]
A=(A_X,A_Y,A_Z);B=(B_X,B_Y,B_Z)

def diag(block):
    x,y,z=block
    vals=[[0]*21 for i in range(12)]
    for i in range(3):
      for j in range(2):
       for k in range(2):
        R=4*i+2*j+k
        for t in range(3):
          vals[R][7*t+i]=y[t][j]*z[t][k]
          vals[R][7*t+3+j]=x[t][i]*z[t][k]
          vals[R][7*t+5+k]=x[t][i]*y[t][j]
    return vals

def cross(block_left,block_right):
    X,Y,_=block_left
    X2,_,Z2=block_right
    vals=[[0]*12 for _ in range(12)]
    for i in range(3):
      for j in range(2):
        for k in range(2):
         row=i*4+j*2+k
         for t in range(3):
           vals[row][2*t+k]=X[t][i]*Y[t][j]
           vals[row][6+2*t+j]=X2[t][i]*Z2[t][k]
    return vals

colA=[0,1,2,4,6,7,8,9,10,12,14,17]
colB=[0,1,2,4,5,7,8,9,10,12,14,17]
items=[('diag_A',diag(A),colA,36),('diag_B',diag(B),colB,56),('cross_AB',cross(A,B),list(range(12)),55),('cross_BA',cross(B,A),list(range(12)),94)]
for name,M,cols,expected in items:
    sub=Matrix([[row[c] for c in cols] for row in M]);D=sub.det(method='domain-ge'); actual=int(D%101)
    assert actual==expected and D!=0,(name,D,expected)
    print(f'{name}: integer_determinant={D} mod101={actual} 12x12 independent SymPy check OK')
print('ALL_FOUR_INDEPENDENT_INTEGER_DETERMINANTS_VERIFIED')

"""Exact generic-rank configuration for ANY positive 3-format and r.
Enormous integers: only small regressions here. The proof is in THEOREM.md.
"""
from verify import incidence
import math, sympy as sp

def universal(shape,r,bit_budget=1000000):
    E,D=incidence(shape);N=len(E);d=len(D)
    B=math.factorial(N)+2;m=(r-1)*(sum(shape)-3)
    # Guard for the executable demo only; not part of the theorem.
    if m and (d+1)**(m-1)*B.bit_length()>bit_budget:
        raise ValueError('bit budget: exact universal integers too large')
    factors=[];j=0
    for g in range(r):
        row=[]
        for s in shape:
            values=[]
            for i in range(s):
                if g==0 or i==0:values.append(1)
                else:values.append(pow(B,(d+1)**j));j+=1
            row.append(values)
        factors.append(row)
    assert j==m
    rows=[]
    for g in range(r):
        w=[factors[g][0][i]*factors[g][1][j]*factors[g][2][k] for i,j,k in E]
        rows += [[int(t)*x for t,x in zip(row,w)] for row in D]
    A=sp.Matrix(rows)
    # DomainMatrix exact rational elimination, no finite-field inference.
    rank=A.to_DM().rank()
    return rank, max((abs(v).bit_length() for row in rows for v in row),default=0),m

if __name__=='__main__':
    for shape,r,expected in [((1,2,2),1,3),((1,2,2),2,4),((2,2,2),1,4),((2,2,2),2,8),((2,2,3),2,10)]:
        got,bits,m=universal(shape,r);assert got==expected
        print('UNIVERSAL_INTEGER',shape,r,'rank',got,'max bits',bits,'variables',m,flush=True)
    try:universal((3,3,3),4)
    except ValueError as e:print('SKIPPED_LARGE',str(e),flush=True)

#!/usr/bin/env python3
"""Replay the six-row SMALL_SEAM auxiliary chart over F_1009."""
import json, sys
from pathlib import Path
P=1009
D=36
EXTRA=[24,25,26,27,29,30,31,32,33,34]
EXPECTED=[800,51,817,160,553,929,500,945,268,530,341,937,486,686,958,587,551,30,601,113,478,115,402,457,828,66]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col))%P for col in zip(*B)] for row in A]

def invdet(A):
    n=len(A); A=[row[:] + idrow for row,idrow in zip(A,eye(n))]; d=1
    for j in range(n):
        i=next(i for i in range(j,n) if A[i][j]%P)
        if i!=j: A[j],A[i]=A[i],A[j];d=-d
        x=A[j][j]%P; d=d*x%P
        A[j]=[u*pow(x,-1,P)%P for u in A[j]]
        for i in range(n):
            if i!=j:
                x=A[i][j]
                A[i]=[(u-x*v)%P for u,v in zip(A[i],A[j])]
    assert [row[:n] for row in A]==eye(n)
    return [row[n:] for row in A],d

def tmul(x,y):
    return [i*j%P for i in x for j in y]

def seed():
    z=1; digits=[]
    for _ in range(240):
        z=(48271*z)%2147483647
        digits.append(z%P)
    I=eye(6)
    return [(x,x) for x in I]+[(digits[i:i+6],digits[i+6:i+12]) for i in range(0,240,12)]

def build():
    points=seed(); I=eye(6)
    assert all(x[0] and y[0] and (x[0]+x[1])%P and all(x[2:]) and sum(x[1:])%P for x,y in points[6:])
    rows=[tmul(x,y) for x,y in points]
    M=rows+[eye(D)[i] for i in EXTRA]
    M_inv,det=invdet(M)
    assert mul(M,M_inv)==eye(D)
    qinv=[];small_dets=[];all_dets=[]
    for x,y in points:
        a=next(i for i,v in enumerate(x) if v);b=next(i for i,v in enumerate(y) if v)
        N=[tmul(u,y) for i,u in enumerate(I) if i!=a]+[tmul(x,v) for i,v in enumerate(I) if i!=b]
        Q=[row[26:] for row in mul(N,M_inv)]
        B,d=invdet(Q)
        assert mul(Q,B)==eye(10)
        assert mul(rows+N,M_inv)==eye(D)[:26]+mul(N,M_inv)
        _,full=invdet(rows+N)
        assert full==d*det%P
        all_dets.append(full);small_dets.append(d);qinv.append(B)
    assert all_dets==EXPECTED
    return {"p":P,"complement":EXTRA,"base_inv":M_inv,"base_det":det,"quotient_inv":qinv,"quotient_det":small_dets,"full_det":all_dets}

def main():
    file=Path(__file__).with_name('certificate.json')
    actual=build()
    if sys.argv[1:]==["--emit"]:
        file.write_text(json.dumps(actual,separators=(',',':'))+"\n")
    assert json.loads(file.read_text())==actual
    print("PASS: 26 independent pure products; 26 invertible 10-dimensional quotient derivatives; all 26 assembled determinants agree.")
    print(f"Base determinant mod {P}: {actual['base_det']}; full determinants: {actual['full_det']}")
if __name__=="__main__": main()

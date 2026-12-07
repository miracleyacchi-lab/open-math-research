#!/usr/bin/env python3
"""Independent exact-rational audit of the Schur-family detector.

Solves the literal inhomogeneous radial equations with p(*)=0. It does
not substitute the claimed divided-difference evaluation into the solve.
"""
from pathlib import Path
import json
import sympy as S

HERE=Path(__file__).resolve().parent
records=[]
for h in range(4,10):
    a=2*h+1;t=list(range(1,a+1));star=h-1
    Y=[S.Matrix([n**e for e in range(h+1,2*h)]+[n**3]) for n in t]
    Z=[S.Matrix([n**e for e in range(3,h+2)]+[n]) for n in t]
    shifts=[];solves=[]
    for i,alpha in [(0,1),(1,-1),(2,0)]:
        rows=[];rhs=[]
        for j in range(a):
            if i==j:continue
            dp=(Z[j]-Z[i])/(t[j]**2-t[i]**2)
            dq=(Y[j]-Y[i])/(t[j]-t[i])
            rows.append(list(dp)+list(dq)+[S.Integer(1)])
            rhs.append(-alpha*dq[0]*dp[1])
        M=S.Matrix(rows)
        # Remove p(*) from the unknowns, assigning that free variable0.
        cols=[j for j in range(2*h+1) if j!=star]
        square=M[:,cols]
        sol=square.inv()*S.Matrix(rhs)
        assert square*sol==S.Matrix(rhs)
        qstar=sol[cols.index(h+star)]
        assert qstar==alpha*t[i]**h,(h,i,qstar)
        shifts.append(qstar)
        solves.append(dict(node=t[i],alpha=alpha,q_star=str(qstar),
                           square_determinant=str(square.det())))
    left=S.Matrix([[-S.Rational(60,11),1,-S.Rational(36,11),S.Rational(85,11)]])
    coeff=S.Matrix([[1,1,1],[1,2,3],[1,S.Rational(1,8),S.Rational(1,27)],
                    [1,S.Rational(1,2),S.Rational(1,3)]])
    assert left*coeff==S.zeros(1,3)
    rhshead=S.Matrix([0,0,sum(shifts),sum(t[i]**2*shifts[i] for i in range(3))])
    evaluation=(left*rhshead)[0]
    expected=S.Rational(49-304*2**h,11)
    assert evaluation==expected and evaluation!=0
    record=dict(h=h,a=a,solves=solves,head_left_null=[str(v) for v in left],
                detector_value=str(evaluation),expected_formula=str(expected))
    records.append(record);print(json.dumps(record),flush=True)
(HERE/'detector_results.json').write_text(json.dumps(records,indent=2)+'\n')
print('ALL_EXACT_RATIONAL_DETECTORS_PASS',len(records),flush=True)

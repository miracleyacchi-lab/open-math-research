#!/usr/bin/env python3
"""Independent integer cross-multiplication, no Fraction or prime routines."""
import json
counts=dict(upper=0,early_lower=0,odd_boundary_lower=0,factor=0)
for h in range(13,502,2):
    X=1<<(h-1); A=2*X*X+2*X+1
    hi=8*X**6+4*X**3+1
    for j in range(5,h-1):
        Y=1<<(h+j)
        assert A*(X*Y-Y+X)*(Y-1)<(2*X**3-1)*Y*Y
        counts['upper']+=1
        num=A*(4*X*Y-4*Y+3*X)*X**3
        rhs=3*Y*Y*hi
        if j<=h-5:
            assert num*(3*Y-2)>rhs
            counts['early_lower']+=1
        if j%2 and j<=h-4:
            assert num*(3*Y-1)>rhs
            counts['odd_boundary_lower']+=1
for h in range(61,10001,60):
    v=1<<((h-1)//5)
    f=v*v-v+1; g=v**8+v**7-v**5-v**4-v**3+v+1
    assert f>1 and g>1 and f*g==v**10-v**5+1
    counts['factor']+=1
assert counts==json.load(open('verification.json'))['exact_checks']
print(json.dumps(counts,indent=2))

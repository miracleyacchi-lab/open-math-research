#!/usr/bin/env python3
"""Exact, dependency-free GF(3) tangent rank audit of 7x9xc, c=26..47.
Literal base-three factor triples in certificates.json; computes every
coefficient directly and uses MSB pivot elimination over GF(3).
Finite mathematical certificate, not Lean-kernel formalization.
"""
from __future__ import annotations
import json
from pathlib import Path

def ternary_add(a1,a2,b1,b2):
    a0=~(a1|a2); b0=~(b1|b2)
    return ((a1&b0)|(a0&b1)|(a2&b2),
            (a2&b0)|(a0&b2)|(a1&b1))

def rank_tangent(factors,c):
    a,b=7,9
    stride=a+b+c
    X=[[x//3**i%3 for i in range(a)] for x,y,z in factors]
    Y=[[y//3**j%3 for j in range(b)] for x,y,z in factors]
    Z=[[z//3**k%3 for k in range(c)] for x,y,z in factors]
    pivots={}
    for k in range(c):
        for j in range(b):
            for i in range(a):
                one=two=0
                for t in range(len(factors)):
                    off=t*stride
                    # Literal partial derivatives of sum of rank-one tensors.
                    for col,q in ((off+i,Y[t][j]*Z[t][k]%3),
                                  (off+a+j,X[t][i]*Z[t][k]%3),
                                  (off+a+b+k,X[t][i]*Y[t][j]%3)):
                        if q==1:one|=1<<col
                        elif q==2:two|=1<<col
                while one|two:
                    p=(one|two).bit_length()-1
                    if p not in pivots:
                        if two>>p&1:one,two=two,one
                        pivots[p]=(one,two)
                        break
                    v1,v2=pivots[p]
                    if one>>p&1:one,two=ternary_add(one,two,v2,v1)
                    else:one,two=ternary_add(one,two,v1,v2)
    return len(pivots)

def main():
    path=Path(__file__).with_name('certificates_26_47.json')
    data=json.loads(path.read_text(encoding='utf-8'))
    assert data['prime']==3
    records=data['records']
    assert [r['c'] for r in records]==list(range(26,48))
    for entry in records:
        c=entry['c']; factors=entry['factors']
        number=(63*c+c+13)//(c+14)
        assert number==entry['r']==len(factors)
        assert all(isinstance(x,int) and isinstance(y,int) and isinstance(z,int) and
                   0<=x<3**7 and 0<=y<3**9 and 0<=z<3**c for x,y,z in factors)
        rank=rank_tangent(factors,c)
        assert rank==entry['rows']==63*c, (c,rank,63*c)
        assert number*(16+c)==entry['cols']
        print(f'FULL_GF3_TANGENT 7x9x{c} rank={rank} rows={63*c} '
              f'cols={entry["cols"]} points={number}',flush=True)
    print('ALL_TWENTY_TWO_FINITE_CERTIFICATES_VERIFIED',flush=True)
    print('NOT_A_LEAN_PROOF_OR_ALL_FORMAT_CONJECTURE',flush=True)

if __name__=='__main__':main()

#!/usr/bin/env python3
"""Independent exact GF(2) reconstruction for 8xmxm m=28..32.
Column/formula construction is target-coordinate-first; rows ordered k,j,i.
Pivot elimination highest-bit, unlike earlier LSB audit for m=8..27.
"""
import json
from pathlib import Path
P=Path(__file__).with_name('finite_certificates_8_to_32.json')
data=json.loads(P.read_text())
for item in data['records']:
    m=item['m']
    if m<28:continue
    pts=item['factors'];stride=8+2*m
    piv={}
    for k in range(m):
        for j in range(m):
            for i in range(8):
                word=0
                for t,(x,y,z) in enumerate(pts):
                    off=t*stride
                    if y>>j&1 and z>>k&1:word|=1<<(off+i)
                    if x>>i&1 and z>>k&1:word|=1<<(off+8+j)
                    if x>>i&1 and y>>j&1:word|=1<<(off+8+m+k)
                while word:
                    key=word.bit_length()-1
                    prev=piv.get(key)
                    if prev is None:piv[key]=word;break
                    word^=prev
    r=len(piv)
    assert r==8*m*m==item['rank'],(m,r)
    print('INDEPENDENT_MSB_KJI',m,'rank',r,'cols',stride*len(pts),flush=True)
print('FIVE_LARGE_WIDTHS_VERIFIED',flush=True)

#!/usr/bin/env python3
"""Fast, deterministic, pure-stdlib GF(2) audit of ALL 25 8xmxm formats.
Verifies fixed public factor arrays, no randomized search or approximations.
"""
import json
from pathlib import Path
F=Path(__file__).with_name('finite_certificates_8_to_32.json')
A=8

def rank(m,pts):
    s=A+2*m
    rows=[0]*(A*m*m)
    for t,(x,y,z) in enumerate(pts):
        off=t*s
        for i in range(A):
            xi=x>>i&1
            for j in range(m):
                yj=y>>j&1
                xy=xi&yj;start=(i*m+j)*m
                for k in range(m):
                    zk=z>>k&1
                    p=(((yj&zk)<<i)|((xi&zk)<<(A+j))|(xy<<(A+m+k)))
                    if p:rows[start+k] |= p<<off
    piv={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            old=piv.get(i)
            if old is None:piv[i]=row;break
            row^=old
    return len(piv)

def main():
    r=json.loads(F.read_text())
    assert [v['m'] for v in r['records']]==list(range(8,33))
    for z in r['records']:
        m=z['m'];n=A*m*m
        expected=(n+(A+2*m-2)-1)//(A+2*m-2)
        pts=z['factors']
        assert z['r']==len(pts)==expected
        assert all(0<x<256 and 0<y<1<<m and 0<w<1<<m for x,y,w in pts)
        k=rank(m,pts)
        assert k==n==z['rank'],(m,k)
        print('A8_GF2_FULL_RANK',m,k,'of',n,'terms',expected,flush=True)
    print('ALL_25_EXPLICIT_A8_CERTIFICATES_EXACT_VERIFIED',flush=True)
if __name__=='__main__':main()

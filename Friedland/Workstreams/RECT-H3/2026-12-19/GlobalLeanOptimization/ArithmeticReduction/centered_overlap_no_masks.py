#!/usr/bin/env python3
"""Original CENTERED arithmetic branch census restricted to a proved overlap.
Does not prove coverage or dispatch in Lean."""
from collections import Counter
from math import isqrt
from hashlib import sha256
counts=Counter()
by_a=Counter()
witness=sha256()
for a in range(25,48):
 for b in range(a,4*a):
    L=a+b-2
    t0=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    assert t0*(t0+a+3)<=2*(a-7)*L<(t0+1)*(t0+a+4)
    for t in range(t0+1,L-5):
        c=L+t
        assert c<(a-1)*(b-1) and b<c and L<=c
        E=a*b*L//(2*L+t)
        j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        assert j*(L-j+1)<=E<(j+1)*(L-j)
        if E<=j*L:
            counts['canonical']+=1
            continue
        R=(a*b*c+L+c-1)//(L+c)
        assert E==a*b-R
        counts['paired']+=1
        counts['paired_receivers']+=a
        ca,cb= (R%a==0),(R%b==0)
        if ca: counts['a_divides']+=1
        if cb: counts['b_divides']+=1
        if ca and cb: counts['both_divide']+=1
        if ca or cb:
            counts['removed']+=1
            counts['receivers_removed']+=a
            by_a[a]+=1
            witness.update(f"{a},{b},{c},{R},{int(ca)},{int(cb)}\n".encode("ascii"))
assert counts['paired']==28335 and counts['canonical']==103088
assert counts['paired_receivers']==983129
assert counts['removed']==counts['a_divides']+counts['b_divides']-counts['both_divide']
print(dict(counts))
print("remaining_formats",counts['paired']-counts['removed'])
print("remaining_receivers",counts['paired_receivers']-counts['receivers_removed'])
print("removed_by_a",dict(by_a))
print("SHA256(a,b,c,R,aDivR,bDivR LF; removed)",witness.hexdigest())

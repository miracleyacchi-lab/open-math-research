"""Produce an eight-cut checked catalogue for Hall & positive branch
crossovers. The actual Lean theorem checks each row independently of tags."""
from itertools import product
from math import isqrt
from pathlib import Path
import sys
def cut(b,c,r,s,p,m):
    return b<=s+p and p<b and b<=m+p and s+(m+p-b)+1<=b and s+p+m<=min(c,r) and (b-s)*(c-s-p)<=r-s-p+m*(m+p-b)
D={"hall":[],"positive":[]}
for a in range(25,48):
 for b in range(a,4*a):
    L=a+b-2;T=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    for t in range(5,L-5):
        c=L+t; E=a*b*L//(2*L+t);j=1
        while j+1<a and (j+1)*(L-j)<=E:j+=1
        branch='positive' if E<=j*L else 'hall' if t<=T else 'paired'
        r=a*b-E; q=r//a
        if branch in D and r%a and r%b and all(cut(b,c,r,q+x,q+y,q+z) for x,y,z in product((0,1),repeat=3)):
            D[branch].append((a,b,c))
assert [len(D[x]) for x in D]==[14,322]
p=Path(sys.argv[1])
for branch,rows in D.items():
    p.joinpath(branch+'.rows').write_text(repr(rows))

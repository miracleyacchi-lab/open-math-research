#!/usr/bin/env python3
"""Diagnostic only: compare the eight-word sufficient screen with exact
canonical cuts on the narrow lower seam. Lean proves the sufficient
implication for all sizes; this script proves no tangent rank."""
import itertools

def primary(b,c,r,s,p,m):
    return (b<=s+p and p<b and b<=m+p and s+(m+p-b)+1<=b
            and s+p+m<=c and max(b-s,0)*max(c-s-p,0)
               <= max(r-s-p,0)+m*max(m+p-b,0) and s+p+m<=r)

def balanced(a,r,n,s):
    q,t=divmod(n*r,a)
    return q<=s<=q+(t!=0)

total=exact=small=0
for a in range(13,25):
    for b in range(a,65):
        L=a+b-2
        for c in range(L+5,min(2*L-6,(a-1)*(b-1)-1)+1):
            r=(a*b*c+L+c-1)//(L+c)
            if a*b-r<=3*b:continue
            total+=1
            arr=[((i+1)*r)//a-(i*r)//a for i in range(a)]
            g=all(primary(b,c,r,arr[(i+2)%a],arr[(i+1)%a],arr[i]) for i in range(a))
            q=r//a
            h=all(primary(b,c,r,s,p,m)
                for eps in itertools.product((0,1),repeat=3)
                for m,p,s in [tuple(q+z for z in eps)]
                if all(balanced(a,r,1,z) for z in (m,p,s))
                and balanced(a,r,2,m+p) and balanced(a,r,2,p+s)
                and balanced(a,r,3,m+p+s))
            assert not h or g
            exact+=int(g);small+=int(h)
print(f'formats={total} exact_canonical={exact} eight_word_sufficient={small}')

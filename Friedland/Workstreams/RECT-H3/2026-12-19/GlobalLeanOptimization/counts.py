"""Arithmetic census only. Not a certificate of tensor rank."""
from collections import Counter, defaultdict

def classify(a,b,c):
    l=a+b-2
    r=((a*b*c-1)//(l+c))+1
    e=a*b-r
    if c<=l+4: return r,"early"
    if e<=3*b: return r,"smallDeficit"
    if c+6<=2*l: return r,"lower"
    return r,("upper34" if b<=34 else "upper35")

def count(lo,hi,width):
    formats=Counter()
    keys=defaultdict(set)
    cap=Counter()
    for a in range(lo,hi+1):
        for b in range(a,width(a)+1):
            u=(a-1)*(b-1)
            for c in range(b+1,u):
                r,k=classify(a,b,c)
                formats[k]+=1
                keys[k].add((a,b,r))
                if c+1==u or classify(a,b,c+1)[0]!=r:
                    cap[k]+=1
    return [(k,formats[k],len(keys[k]),cap[k]) for k in formats]

for name,lo,hi,width in (
    ('small',13,24,lambda a:64),('middle',25,47,lambda a:4*a-1)):
    print(name,'class formats plateau_keys full_scope_caps')
    for row in count(lo,hi,width): print(*row)

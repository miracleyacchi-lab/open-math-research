from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import runpy
import sys

assert __debug__
m=runpy.run_path(sys.argv[1])
box=m['box']
terminal=Counter()
outer=Counter()
def walk(a,A,x,z,s,depth=0):
    result=box(a,A,x,z,s)
    if result:
        terminal[result]+=1
        outer[result]+=1
        return
    if a==A and z-x<x/8:
        labels=[box(a,A,x,z,s,s+F(j,16),s+F(j+1,16)) for j in range(16)]
        if all(labels):
            terminal.update(labels)
            outer['Q_split']+=1
            return
    assert depth<24
    if a<A and (A+1)*x>a*z:
        mid=(a+A)//2
        walk(a,mid,x,z,s,depth+1)
        walk(mid+1,A,x,z,s,depth+1)
    else:
        y=(x+z)/2
        walk(a,A,x,y,s,depth+1)
        walk(a,A,y,z,s,depth+1)
for s in range(2,16):
    edges=[4,8,16,32,64,128,256,400]
    for x,z in zip(edges,edges[1:]):
        walk(25,47,F(x),F(z),s)
assert outer=={'empty':216,'width':92,'projective':862,'Q_split':2},outer
assert sum(terminal.values())==1202
print('outer:', dict(sorted(outer.items())))
print('terminal:', dict(sorted(terminal.items())))

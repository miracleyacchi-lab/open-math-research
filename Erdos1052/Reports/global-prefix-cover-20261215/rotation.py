"""Replay the transfer bands and exact finite interval tests (no float decisions)."""
import ast
from fractions import Fraction as F
from pathlib import Path
import sys
from cover import log_bounds
p=Path(__file__).resolve().parent
s=p.joinpath('cover10m_final.log').read_text().splitlines()
r=p.joinpath('cover10m_final.replay.log').read_text().splitlines()
assert s[1:]==r[1:] # only cache sizes in line 1 may differ
bands=ast.literal_eval(s[-1].removeprefix('bands '))
assert len(bands)==10
N=1000000
l2,u2=log_bounds(F(2));l54,u54=log_bounds(F(5,4))
end=int(sys.argv[1]) if len(sys.argv)>1 else 10000
power=5**32
remaining=[]
for X in range(33,end+1):
    power*=5;Y=power.bit_length()-1
    j=Y-2*X;assert j>=0
    lo=N*(X*l54-j*u2);hi=N*(X*u54-j*l2)
    if any(lo<=u and hi>=l for l,u in bands):remaining.append(X)
print('X range 33..',end,'candidates',len(remaining),'excluded',end-32-len(remaining))
print('candidates <=100', [x for x in remaining if x<=100])
print('X=33 survives',33 in remaining)
print('exact density bound',F(sum(u-l for l,u in bands),693147))
assert F(sum(u-l for l,u in bands),693147)<F(276,1000)
print('PASS')

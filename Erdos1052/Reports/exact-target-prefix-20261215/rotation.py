import ast,sys
from fractions import Fraction as F
from pathlib import Path
from common import log_bounds
p=Path(__file__).resolve().parent
a=(p/'tight10m.log').read_text().splitlines()
b=(p/'tight10m_replay.log').read_text().splitlines()
assert a[0]==b[0] and a[-2:]==b[-2:]
bands=ast.literal_eval(a[-1].removeprefix('ranges '))
N=10**6
l2,u2=log_bounds(F(2));l54,u54=log_bounds(F(5,4))
power=5**32; survivors=[]
for X in range(33,10001):
    power*=5;Y=power.bit_length()-1;j=Y-2*X
    lo=N*(X*l54-j*u2);hi=N*(X*u54-j*l2)
    if any(lo<=v and hi>=u for u,v in bands):survivors.append(X)
print('exact rotation tests X=33..10000; survivors',len(survivors),'excluded',9968-len(survivors),'min survivor',min(survivors))
width=sum(v-u for u,v in bands)
density=F(width,693147)
assert density<F(275,1000)
print('exact density upper',density,'< 0.275')
print('PASS')

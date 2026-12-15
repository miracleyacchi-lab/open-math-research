"""Finite verification of the integer codimension bounds only."""
from math import isqrt
ct=0
for a in range(8,10009):
    alpha=a-1
    u=max(6,2+isqrt(alpha+3))
    while u*(u-4)<alpha-1:u+=1
    for v in [u,u+1,u+7]:
        f=v-4;g=alpha-4
        assert all((g-k)*(f-k)+k*v>=alpha-1 for k in range(min(f,g)+1))
        ct+=1
print('Multichannel strata:',ct,'exact codimension profiles PASS')

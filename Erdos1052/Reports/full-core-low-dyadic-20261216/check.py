from fractions import Fraction as F
from math import gcd
x=F(1,64)
assert F(13,16)/(1-x)+F(1,12)/(1-x/16)<1-x/2-x*x/(1-x*x)
assert F(32,45)<F(59,64)
assert F(32,21)<F(20,13)
# Congruence proof over the complete period (not primality sampling).
n=0
for m in range(10,610,4):
    assert (pow(2,m+3,5)-7)%5==0
    if m%10==6: assert (pow(2,m+2,11)-3)%11==0
    if m%10==2: assert (m+3)%5==0
    if m%10==4: assert (m+1)%5==0
    n+=1
c=0
for r in range(1,16):
    if gcd(r,15)!=1: continue
    for u in range(1,16,2):
        if pow(r,u,3)==2 and pow(r,u,5)==4: assert r==14
        c+=1
print('PASS exact inequalities=3, period residues=%d, exponent residues=%d'%(n,c))

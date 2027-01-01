from math import factorial,prod
from sympy import factorint
T=14
M=4
while factorial(M)<=2**T*4**M:M+=1
print(T,M,T+2*M-3)
for a in range(1,T+2*M-2):
 Z=2**a+1
 F=factorint(Z)
 assert prod(p**e for p,e in F.items())==Z
 lower=a+1-len(F)-sum(p%8==3 for p in F)
 if lower<=T:print(a,lower)

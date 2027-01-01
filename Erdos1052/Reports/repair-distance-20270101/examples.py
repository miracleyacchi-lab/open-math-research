from math import prod,gcd
import sys
M=int(sys.argv[1])
S=[1]*M
for p in range(2,M):
 if S[p]!=1:continue
 for j in range(p,M,p):
    x=p
    while j%(x*p)==0:x*=p
    S[j]*=1+x
from sympy import factorint
out=[]
for n in range(2,M,2):
 if S[n]>=2*n or (len(sys.argv)>2 and S[n]*10<19*n):continue
 d=2*n//gcd(2*n,S[n])
 if d%2==0:continue
 F=factorint(d)
 if len(F)!=1:continue
 s,e=next(iter(F.items()))
 if n//d%s==0 or S[n]%s==0 or e<2:continue
 f=factorint(n)
 if max(f)<=s or any(S[n]//(2*n//d)%q==0 for q in f):continue
 out.append((1-S[n]/(2*n),n,f,d,S[n]//(2*n//d)))
print(len(out));print(sorted(out)[:4])

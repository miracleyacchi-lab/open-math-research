from sympy import factorint,isprime
def paths(q,e):
 s={}; todo=[(q**e+1,())]
 while todo:
  n,path=todo.pop(0)
  for p,i in factorint(n,limit=20000 if n.bit_length()>64 else None).items():
   if p in (2,3) or not isprime(p):continue
   t=path+(int(p),)
   if i>1:return t,t
   if p in s:return s[p],t
   s[p]=t;todo.append((p+1,t))
import json
from math import gcd,prod
proof={}
def cert(p):
 if p==2 or p in proof:return
 fs=[int(r) for r,i in factorint(p-1).items() for _ in range(i)]
 assert prod(fs)==p-1
 for r in fs:cert(r)
 g=next(g for g in range(2,p) if pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//r,p)-1,p)==1 for r in fs))
 proof[p]=[g,fs]
cases=[]
for q in [3,2]:
 D=[]
 for e in list(range(1,97))+([128,256,512,1024,2048] if q==3 else [2048,4096]):
  if any(e%d==0 and e//d%2 for d in D):continue
  z=paths(q,e)
  if z:
   for t in z:
    for p in t:cert(p)
   cases.append((q,e,*z));D.append(e)
 print(q,D,flush=True)
json.dump([cases,proof],open('/tmp/proof.json','w'),indent=1)

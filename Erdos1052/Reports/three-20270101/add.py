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
cases,pr=json.load(open('/tmp/proof.json'))
proof.update({int(k):v for k,v in pr.items()})
tables=[]
for q in [3,2]:
 for d in range(q-1,97):
  if any(q==u and d%v==0 and d//v%2 for u,v,*_ in cases):continue
  todo=[q**d+1]; rows=[]
  for n in todo:
   fs=[int(r) for r,i in factorint(n).items() for _ in range(i)]
   for r in fs:
    cert(r)
    if r>3:todo.append(r+1)
   rows.append(fs)
  tables.append((q,d,rows))
json.dump([cases,proof],open('/tmp/proof.json','w'),separators=(',',':'))
json.dump(tables,open('/tmp/rows.json','w'))

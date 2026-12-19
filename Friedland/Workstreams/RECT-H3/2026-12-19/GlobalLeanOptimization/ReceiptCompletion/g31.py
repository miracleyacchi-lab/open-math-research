from itertools import product
from collections import Counter
from functools import cache
from pathlib import Path
exec(Path(__file__).with_name('actual.py').read_text().split('C=Counter()')[0])
K=Counter(); unique=set()
C=Counter()
K=Counter(); unique=set()
for a in range(25,48):
 for b in range(a,4*a):
  L=a+b-2
  for t in range(5,L-5):
   c=L+t; E=a*b*L//(2*L+t);r=a*b-E
   j=1
   while j+1<a and (j+1)*(L-j)<=E:j+=1
   if E>j*L:continue
   cls='equal' if E==j*(L-j+1) else 'slack'
   cover='div' if not(r%a and r%b) else 'orient' if ok(a,b,c,r) or ok(b,a,c,r) else 'remain'
   
   if cover=='remain' and cls=='slack':
    path='G12' if r>=j*c else 'WIDE' if a>=3*j and j>=6 else 'T5' if j==5 else 'G28-middle'
    C[path]+=1
    if path=="G28-middle": K[j]+=1; unique.add((j,a,E-j*(L-j+1),j*c-r))
print(C)
print(K,len(unique))

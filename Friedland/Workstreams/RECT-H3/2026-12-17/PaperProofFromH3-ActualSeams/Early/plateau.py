from pathlib import Path
from collections import Counter
A={}
for a in range(4,11):
 for gap in range(1,a-2):
  D=a-2-gap; J=a+gap-2
  for parity in [0,1]:
   b0=a+(parity-a)%2; U=max(b0+2,(a*D*J)//2+3)
   prev=None
   terminal=None
   for b in range(b0,U+3,2):
    c=b+gap; r=(a*b*c+a+b+c-3)//(a+b+c-2)
    S=a*b-2*r
    assert (a*b-S)%2==0 and S*(2*b+J)<=a*b*D<(S+2)*(2*b+J)
    if prev is not None: assert prev<=S
    if prev!=S and b>3*a: A[a,b,c,r]=S
    prev=S
    terminal=S
   assert (a*D-2*(terminal+2))<=0
rows=[]
for file in ['base4-8.log','base9-10.log']:
 for l in Path(file).read_text().splitlines():
  a,b,c,r,m,n,s,seed=map(int,l.split())
  assert m==s and seed==1 and m>0 and n>=m
  rows.append((a,b,c,r))
assert len(rows)==len(set(rows))==39 and set(rows)==set(A)
print('direct plateau starts past b=3a agree with fixed GF1009 seed keys',len(rows))
print('per first axis',sorted(Counter(a for a,_,_,_ in rows).items()))

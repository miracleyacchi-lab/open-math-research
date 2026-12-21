from pathlib import Path
from hashlib import sha256
import json,sys
path,out=map(Path,sys.argv[1:])
assert sha256(path.read_bytes()).hexdigest()=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
p=1009
Q=N=AF=None
with path.open() as f:
 for line in f:
  if line.startswith('kernel window 0'): break
 for line in f:
  if line.startswith('mat input '):
   _,_,r,c,*s=line.split(); assert (r,c)==('49','56')
   s=list(map(int,s)); A=[s[i*56:(i+1)*56] for i in range(49)]
   Q=[r[:49] for r in A]; AF=[r[49:] for r in A]
  if line.startswith('mat basis '):
   _,_,r,c,*s=line.split(); assert (r,c)==('56','7')
   s=list(map(int,s)); N=[s[i*7:(i+1)*7] for i in range(56)]; break
top=N[:49]
assert N[49:]==[[int(i==j) for j in range(7)] for i in range(7)]
mul=lambda a,b:[[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
assert mul(Q,top)==[[(-v)%p for v in row] for row in AF]
I=[[int(i==j) for j in range(49)] for i in range(49)]
G=[a+b for a,b in zip(Q,I)]
for i in range(49):
 j=next(j for j in range(i,49) if G[j][i])
 G[i],G[j]=G[j],G[i]
 a=pow(G[i][i],-1,p);G[i]=[x*a%p for x in G[i]]
 for j in range(49):
  if i!=j:
   a=G[j][i];G[j]=[(x-a*y)%p for x,y in zip(G[j],G[i])]
assert [r[:49] for r in G]==I
L=[r[49:] for r in G]
assert mul(L,Q)==I
out.write_text(json.dumps(dict(Q=Q,AF=AF,Ntop=top,L=L),separators=(',',':'))+'\n')

"""Search one-slot cyclic prototypes only after exact pair-colour completeness."""
import hashlib,importlib.util,json,math,random,sys
from pathlib import Path
spec=importlib.util.spec_from_file_location('proto',Path(__file__).with_name('prototype_base.py'))
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
a,b,c,I,J=map(int,sys.argv[1].split(','))
B=b//I;C=c//J;L=math.lcm(I,J)
assert b==B*I and c==C*J
r=(a*b*c+a+b+c-3)//(a+b+c-2);assert r==I*J
P=next(z for x in range(1,100) if (z:=x*L+1)>2 and all(z%d for d in range(2,math.isqrt(z)+1)))
rng=random.Random(2442026+a+b+c)
def get(p,n,k):
 while True:
  aa=rng.sample(range(p),n);bb=rng.sample(range(p),k)
  if len({(x+y)%p for x in aa for y in bb})==p:return aa,bb
m.P,m.A,m.B,m.C,m.I,m.J,m.S,m.ROWS,m.COLS=P,a,B,C,I,J,1,a*B*C,a+b+c
best=0
ux=[get(I,a,C) for _ in range(130)];vx=[get(J,a,B) for _ in range(130)]
for t in range(14000):
 u,w=rng.choice(ux);v,z=rng.choice(vx)
 x=dict(shape=[a,b,c],p=P,blocks=[I,J],local=[a,B,C],r=r,trial=t,slots=[dict(u=u,v=v,z=z,w=w,a=[1]*a,b=[1]*B,c=[1]*C)])
 M=m.prototype(x);l=m.pivots(M);h=len(l)
 if h>best: print(f'{t} rank {h}/{m.ROWS}',flush=True);best=h
 if h==m.ROWS:
  roots=[next(r for r in range(1,P) if pow(r,order,P)==1 and len({pow(r,t,P) for t in range(order)})==order) for order in (I,J)]
  x.update(pivot_columns=l,matrix_sha256_le_i64=hashlib.sha256(M.astype('<i8').tobytes()).hexdigest(),primitive_roots=roots)
  Path(f'witness-{a}-{b}-{c}.json').write_text(json.dumps(x,sort_keys=True,indent=2)+'\n'); print('FULL',P,roots,flush=True);break

"""Test exact cyclic prototypes in reduced dimensions; no Lean outcome implied."""
from pathlib import Path
import importlib.util, json, math, sys, random, hashlib
# Use the same tested prototype construction for each block factorization.
spec=importlib.util.spec_from_file_location('ref',str(Path(__file__).resolve().parent.parent / 'NineSymmetricBlock' / 'symmetry_search.py'))
ref=importlib.util.module_from_spec(spec); spec.loader.exec_module(ref)
cases=[(9,25,28),(9,63,65),(9,85,88),(9,104,105),(9,143,147),(9,198,200)]
if len(sys.argv)>1: cases=[tuple(map(int,sys.argv[1].split(',')))]
for a,b,c in cases:
 d=a+b+c-2; r=(a*b*c+d-1)//d
 fac=sorted((a*(b//i)*(c//j),i,j,r//(i*j))
    for i in range(1,b+1) for j in range(1,c+1)
    if b%i==0 and c%j==0 and r%(i*j)==0)
 done=False
 for rows,I,J,S in fac[:3]:
  if rows>450:break
  A,B,C=a,b//I,c//J
  for P in (2,3,101):
   ref.P,ref.I,ref.J,ref.S,ref.A,ref.B,ref.C=P,I,J,S,A,B,C
   ref.ROWS=rows;ref.COLS=S*(A+I*B+J*C)
   seed=23000+a+b+c+I*J+P
   rng=random.Random(seed);best=0
   for t in range(140 if rows<300 else 35):
    com={nm:[rng.randrange(p) for _ in range(n)] for nm,p,n in [('u',I,A),('w',I,C),('v',J,A),('z',J,B)]}
    slots=[com|{nm:([1]*n if S==1 else [rng.randrange(1,P) for _ in range(n)])
                for nm,n in [('a',A),('b',B),('c',C)]} for _ in range(S)]
    x=dict(shape=[a,b,c],p=P,blocks=[I,J],local=[A,B,C],r=r,trial=t,seed=seed,slots=slots)
    m=ref.prototype(x);ix=ref.pivots(m)
    best=max(best,len(ix))
    if len(ix)==rows:
     x.update(pivot_columns=ix,matrix_sha256_le_i64=hashlib.sha256(m.astype('<i8').tobytes()).hexdigest())
     f=Path(f'witness-{a}-{b}-{c}.json');f.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
     print(f'PASS {a,b,c}: {rows} rows, {(I,J,S)}, prime={P}, trial={t}',flush=True);done=True;break
   if done:break
   print(f'tried {a,b,c} {(I,J,S)} prime={P}, best={best}/{rows}',flush=True)
  if done:break

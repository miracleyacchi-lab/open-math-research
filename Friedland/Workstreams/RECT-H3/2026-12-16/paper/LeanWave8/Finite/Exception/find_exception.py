#!/usr/bin/env python3
import json,random
from pathlib import Path
from search import make,pivots

a,b,c,r=6,11,43,49
rng=random.Random(8053777)
wanted=a*b*c
best=0
for trial in range(12000):
    pts=[(x,rng.randrange(1,1<<b),rng.randrange(1,1<<c)) for x in rng.sample(range(1,1<<a),r)]
    if len(pivots([sum(y<<(i*b) for i in range(a) if x>>i&1) for x,y,z in pts])) < r: continue
    rk=len(pivots(make(r,a,b,c,pts)))
    if rk>best:
        best=rk
        print(trial,rk,flush=True)
    if rk==wanted:
        Path('wit-6-11-43.json').write_text(json.dumps(pts)+'\n')
        break
else:
    raise ArithmeticError(best)

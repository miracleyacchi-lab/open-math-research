#!/usr/bin/env python3
"""Find and replay only these exact finite first-width certificates."""
from search import make, pivots
from quotient_render import generate
from pathlib import Path
import random,json
for a,b,c in ((5,10,12),(6,20,21),(6,21,22)):
    L=a+b+c-2
    r=(a*b*c+L-1)//L
    rand=random.Random(123444+a+b+c)
    out=Path(f'wit-{a}-{b}-{c}.json')
    for j in range(32):
        pts=[(x,rand.randrange(1,1<<b),rand.randrange(1,1<<c)) for x in rand.sample(range(1,1<<a),r)]
        if len(pivots(make(r,a,b,c,pts)))==a*b*c:
            out.write_text(json.dumps(pts))
            generate(a,b,c,reduced=True)
            print(a,b,c,j,flush=True)
            break
    else:
        print(a,b,c,'failed',flush=True)

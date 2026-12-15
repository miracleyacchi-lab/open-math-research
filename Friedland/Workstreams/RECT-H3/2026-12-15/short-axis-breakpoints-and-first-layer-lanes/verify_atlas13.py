import json
from pathlib import Path
a=13
C=[]
N=[]
for gap in range(1,a-2):
    D=a-2-gap
    J=a+gap-2
    def rank(b):
        return (a*b*(b+gap)+2*b+J-1)//(2*b+J)
    for b in range(3*a+1,(a*D*J-J+1)//2+4):
        r=rank(b)
        if r-rank(b-2)==a:
            continue
        L=a+b-2
        E=a*b-r
        t=max(i for i in range(1,a) if i*(L-i+1)<=E)
        row=(a,b,b+gap,r)
        C.append(row)
        if E>t*L: N.append(row)
m=json.loads(Path("ATLAS_13.json").read_text())
assert len(C)==55 and len(N)==23
assert len(m["one_level"])==18 and len(m["two_level"])==5
assert sorted(N)==sorted(tuple(c[:4]) for rows in m.values() for c in rows)
print("PASS: 55 checkpoints; 32 prior canonical-positive; 23 exact replay manifest")

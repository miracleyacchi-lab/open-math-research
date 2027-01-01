import runpy,json
from pathlib import Path
from search import check
from ys import run
p=Path(__file__).resolve().parent.parent/'three-20270101'
info=runpy.run_path(str(p/'verify.py'))
T=info['T']
rows=json.loads((p/'rows.json').read_text())
for q in (2,3):
    S={}
    for r,b,R in rows:
        if r!=q or len(T[q,b])!=len(set(T[q,b])):continue
        c=sum(fs.count(3) for fs in R)
        d=c if q==2 else b-c
        h=sum(fs.count(2) for fs in R)
        if d<1 or (3**d).bit_length()!=(b-h+1 if q==2 else h):continue
        S[b]=d
    print(q,S)
    if q==2:assert max(S.values())<=6
    else:assert all(b<=4 or d>=5 for b,d in S.items())
assert all(5 in T[3,b] for b in [2])
assert all(7 in T[3,b] for b in [3,4])
check(1,[5],10)
check(3,[7],9)
for d in range(1,13):run(d)

"""Structural preprocessing only: no elimination arithmetic or dense products."""
import json
from collections import deque
from pathlib import Path
def peel(a):
    n=len(a['recipe'])
    rows=[{} for _ in range(n)]
    cols=[{} for _ in range(n)]
    for i,j,z in a['entries']:
        assert z%1009!=0
        rows[i][j]=cols[j][i]=z
    todo=deque([(False,i) for i in range(n) if len(rows[i])==1]+[(True,i) for i in range(n) if len(cols[i])==1])
    out=[]
    while todo:
        which,k=todo.popleft()
        src=cols if which else rows
        if len(src[k])!=1: continue
        l,z=next(iter(src[k].items()))
        i,j=(l,k) if which else (k,l)
        out.append((which,i,j,z))
        for a1 in list(cols[j]):
            del rows[a1][j]
            if len(rows[a1])==1: todo.append((False,a1))
        cols[j].clear()
        for b1 in list(rows[i]):
            del cols[b1][i]
            if len(cols[b1])==1: todo.append((True,b1))
        rows[i].clear()
    n2=n-len(out)
    off=0
    for i,r in enumerate(rows):
        off+=sum(1 for j in r if (i//1103)!=(j//1104))
    return {'n':n,'orig_nnz':len(a['entries']),'pivots':len(out),'remain':n2,'nnz_remain':sum(map(len,rows))}
if __name__=='__main__':
    for p in sorted(Path('/tmp/g29-krylov').glob('g29_small*.json')):
        print(p.name,peel(json.loads(p.read_text())))

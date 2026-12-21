#!/usr/bin/env python3
"""External screening only: fixed exactScaled tape entries mod1009, no Lean receipts.
Reproducible active row/column greedy Markowitz choices, at most 32 per first pair.
No new physical tape generation, moments or theorem imports."""
import csv, hashlib, json, sys
from pathlib import Path
root=Path(sys.argv[1])
manifest=dict((s.lstrip("*").removeprefix("./"),h) for h,s in
              (line.split(maxsplit=1) for line in (root/"SHA256SUMS").read_text().splitlines()))
p=1009
out=csv.writer(sys.stdout, delimiter="\t",lineterminator="\n")
out.writerow(["bank","n","nnz0","singleton_rows0","singleton_cols0","raw_schur_steps_tested",
              "actual_fill_created","peak_active_nnz","remaining_n","remaining_nnz",
              "max_active_pivot_rectangle","source_sha256"])
for bank in ("010","011","230","231","450","451","670","671"):
    i,j,s=map(int,bank)
    f=f"arithmetic-input/split_{i}_{j}_{s}.json"
    encoded=(root/f).read_bytes()
    sha=hashlib.sha256(encoded).hexdigest()
    assert sha==manifest[f]
    dat=json.loads(encoded)
    rows=[dict(x) for x in dat["rows"]]
    n=dat["n"]
    assert len(rows)==n
    assert all(0<=k<n and 0<v<p for r in rows for k,v in r.items())
    assert all(len(rows[i])==len(r) for i,r in enumerate(dat["rows"]))
    cols=[set() for _ in range(n)]
    for i,r in enumerate(rows):
        for j in r: cols[j].add(i)
    nnz=sum(map(len,rows)); peak=nnz; made=0; rect=0
    nr=sum(len(r)==1 for r in rows); nc=sum(len(c)==1 for c in cols)
    steps=32 if bank in ("010","011") else 0
    for _ in range(steps):
        cost,i,j=min(((len(r)-1)*(len(cols[j])-1),i,j)
                     for i,r in enumerate(rows) for j in r)
        rect=max(rect,cost)
        w=pow(rows[i][j],-1,p)
        nxt=list(rows[i].items())
        for k in sorted(cols[j]-{i}):
            row=rows[k]
            factor=row.pop(j)*w%p
            cols[j].remove(k)
            for l,v in nxt:
                if l==j: continue
                had=l in row
                x=(row.get(l,0)-factor*v)%p
                if not had and x:
                    made+=1
                    cols[l].add(k)
                if had and not x:
                    del row[l]
                    cols[l].remove(k)
                if x: row[l]=x
        for l,v in nxt: cols[l].remove(i)
        rows[i].clear()
        for k,row in enumerate(rows):
            assert all(k in cols[l] for l in row)
        assert sum(map(len,rows))==sum(map(len,cols))
        peak=max(peak,sum(map(len,rows)))
    out.writerow([bank,n,nnz,nr,nc,steps,made,peak,n-steps,sum(map(len,rows)),rect,sha])

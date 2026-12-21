"""Read-only deterministic sparse elimination feasibility on the pinned 670 residual numeric tape."""
import hashlib,json,time
from pathlib import Path
p=Path("h3-g29-rehydrate/arithmetic-input/split_6_7_0.json"); raw=p.read_bytes()
h=hashlib.sha256(raw).hexdigest()
assert h=="cc480f8f81b67e916a5a9defb2891945dc27bb535e1a31a94c6e4a84af12dbd5"
x=json.loads(raw); n=x["n"]; P=1009
rows={i:{j:v%P for j,v in a if v%P} for i,a in enumerate(x["rows"])}
cols={j:set() for j in range(n)}
for i,row in rows.items():
    for j in row: cols[j].add(i)
initial=sum(map(len,rows.values())); nnz=peak=initial
units=units_nonfill=total_updates=fill_added=0
total_lower=total_upper=0
start=time.monotonic()
for k in range(n):
    if time.monotonic()-start>18:
        print(dict(status='time limit',completed=k,nnz=nnz,peak=peak,updates=total_updates,fill=fill_added)); break
    if not rows: break
    score=lambda i,j: (len(rows[i])-1)*(len(cols[j])-1)
    candidates=((score(i,j),rows[i][j] not in (1,P-1),i,j) for i,row in rows.items()
                if row for j in [min(row,key=lambda j:(len(cols[j]),row[j] not in (1,P-1),j))])
    try: _,nonunit,i,j=min(candidates)
    except ValueError:
        print(dict(status='singular',completed=k)); break
    pivot=rows.pop(i); v=pivot[j]
    units+=not nonunit
    units_nonfill+=(len(pivot)==1 or len(cols[j])==1) and not nonunit
    consumers=cols[j]-{i}
    total_lower+=len(consumers); total_upper+=len(pivot)-1
    pinv=pow(v,-1,P)
    for t in pivot: cols[t].remove(i)
    nnz-=len(pivot)
    for r in consumers:
        row=rows[r]; f=row.pop(j)*pinv%P; nnz-=1
        for t,w in pivot.items():
            if t==j: continue
            total_updates+=1
            a=row.get(t,0); b=(a-f*w)%P
            if b:
                row[t]=b
                if not a: cols[t].add(r); nnz+=1; fill_added+=1
            elif a:
                del row[t]; cols[t].remove(r); nnz-=1
    del cols[j]
    peak=max(peak,nnz)
else:
    print(dict(status='full pivots',sha256=h,n=n,initial_nnz=initial,peak_nnz=peak,unit_pivots=units,
               unit_zero_fill_pivots=units_nonfill,scalar_updates=total_updates,fill=fill_added,
               lower_offdiag=total_lower,upper_offdiag=total_upper,wall_s=round(time.monotonic()-start,3)))

#!/usr/bin/env python3
import collections, hashlib, json, sys
from pathlib import Path

def section(p):
    a=p.read_text(encoding='utf-8')
    st=a.index(r'\sechead{952}')
    en=a.index(r'\sechead{955}',st)
    return a[st:en]

p=Path(sys.argv[1])
txt=section(p)
v23=section(p.with_name('Friedland-V23.tex'))
assert txt == v23
st=txt.index('\\hline\n')+len('\\hline\n')
en=txt.index(r'\end{array}',st)
table=txt[st:en]
rows=[]
for line in table.splitlines():
    line=line.strip().removesuffix(r'\\')
    if not line: continue
    fields=line.split('&')
    assert len(fields)==15
    for j in range(0,15,5):
        i,g,h,m,r=fields[j:j+5]
        rows.append((int(i),int(g),None if h=='-' else int(h),int(m),tuple(map(int,r.split('/')))))
assert sorted(i for i,*_ in rows)==list(range(75))
ord_groups=collections.defaultdict(set)
ord_edges=collections.Counter()
pair_extra=collections.Counter()
pair_sender={}
def add(i,g,j,k):
    assert 0<=g<75 and g!=i
    ord_groups[g,i].update([j,k])
    ord_edges[g]+=2
for i,g,h,m,r in rows:
    assert g!=h and 0<=m<=64
    assert h is not None or m==0
    for j in range(8):
        for k in range(j+1,8):
            if (j,k)==(6,7): continue
            use_h=((j,k)==(0,1)) if m==64 else bool((m>>j)&1)
            add(i,h if use_h else g,j,k)
    if len(r)==1:
        add(i,r[0],6,7)
    else:
        a,b=r
        assert i!=a and i!=b and 0<=a<b<75 and (a,b) not in pair_sender
        pair_sender[a,b]=i
        pair_extra.update([a,b])
    if i>=67:
        for j in range(8):
            add(i,i-67,j,8)
assert sorted(pair_sender)==[(j,j+1) for j in range(35,75,2)]
for (a,b),i in pair_sender.items():
    assert not any(ord_groups[g,k] for g,k in [(a,b),(b,a),(a,i),(b,i)])
base_n=lambda g:8+(g>=67)
assert sum(base_n(g) for g in range(75))==608
max_group=max(map(len,ord_groups.values()))
g_width={g:sum(len(ord_groups[g,i]) for i in range(75))+3*pair_extra[g] for g in range(75)}
assert max_group==9 and max(g_width.values())==25
tot={g:ord_edges[g]+pair_extra[g] for g in range(75)}
for g,k in tot.items():
    n=base_n(g)
    assert not ord_groups[g,g]
    assert k== (64 if g<=34 else 63 if g<=66 else 9)
    assert 608-n+k >= (25-n)*(47-n)
print(json.dumps(dict(section_sha256=hashlib.sha256(txt.encode()).hexdigest(), identical_v23=True,
    groups=len(rows),original_marks=608, distinct_masks=sorted({m for _,_,_,m,_ in rows}),
    exceptional_mask64_rows=[i for i,_,_,m,_ in rows if m==64],
    ordinary_edge_columns={g:ord_edges[g] for g in range(75)},
    pair_sender={f'{a}/{b}':i for (a,b),i in pair_sender.items()},max_ordinary_group=max_group,
    maximum_group_sum_plus_pair3=max(g_width.values()),total_extra_columns=tot,
    limit="arithmetic/routing audit only; no physical matrix rank / Lean / GridSpan"),indent=2))

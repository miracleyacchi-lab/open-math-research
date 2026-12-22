"""Actual old SHA custody, separating row checks from accepted aggregates."""
import csv,re
from pathlib import Path
r=Path.cwd();d=r/'h3-publish-1521'
p='OfficialReplay/Recovery/'
def lt(path):
 return {x['module']:x for x in csv.DictReader(path.open(),delimiter='\t')}
t=lt(d/p/'EXACT-ALLOC-prior.tsv'); t.update(lt(d/p/'EXACT-ALLOC-1521.tsv'))
rows={'A19B1':7,'A25B0':7,'A21B0':8,'A22B0':8,'A22B1':8,'A22B2':7,'A23B0':8,'A24B0':8}
f=(d/p/'RESTORE-387-GROUPS-1521.tsv').open('w')
o=csv.writer(f,delimiter='\t',lineterminator='\n')
o.writerow(('group','historical_rows','accepted_exact_leaf_count','total_leaf_count','exact_rows','aggregate_identity','incomplete_scope_rows'))
completed=[];unverified=0;incomplete=0
for g,n in rows.items():
 m=f'ThirdAlloc{g}'
 sizes=[2,2,2,1] if g=='A19B1' else [1]*n
 ok=t.get(m,{}).get('identity')=='exact'
 good=[i for i in range(len(sizes)) if t.get(f'{m}Residual{i}',{}).get('identity')=='exact']
 nr=sum(sizes[i] for i in good)
 if ok:
  assert nr==n
  completed.append(g)
 uncovered=0 if ok else n
 incomplete+=uncovered;unverified+=n-nr
 o.writerow((g,n,len(good),len(sizes),nr,t.get(m,{}).get('identity','not accepted'),uncovered))
print(f'Complete groups this checkpoint: {", ".join(completed)}')
print(f'Incomplete groups: {len(rows)-len(completed)}, their full scope rows: {incomplete}, individually not exact-accepted rows: {unverified}')

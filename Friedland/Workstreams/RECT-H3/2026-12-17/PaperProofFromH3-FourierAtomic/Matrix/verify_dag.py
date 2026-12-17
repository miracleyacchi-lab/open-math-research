"""Check the order and local source paths. This does not verify mathematics."""
from pathlib import Path
from graphlib import TopologicalSorter
import csv
p=Path(__file__).resolve().parent
with (p/'ATOMS.tsv').open() as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
ids={x['id'] for x in rows}
assert len(rows)==len(ids)
edge={x['id']:set(filter(None,x['depends_on'].split(','))) for x in rows}
assert all(x<=ids for x in edge.values())
order=list(TopologicalSorter(edge).static_order())
assert order[-1]=='stationary_handoff'
for row in rows:
    assert (p.parent/row['source']).is_file(),row['source']
print(len(rows),'named steps;',sum(map(len,edge.values())),'dependencies; acyclic; all local source paths available')
print(' → '.join(order))

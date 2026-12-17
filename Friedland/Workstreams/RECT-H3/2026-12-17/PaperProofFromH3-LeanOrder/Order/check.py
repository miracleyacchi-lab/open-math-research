"""Verify work-order DAG and pinned source byte identities, not a Lean proof."""
from pathlib import Path
from hashlib import sha256
import csv,json,subprocess,sys
from graphlib import TopologicalSorter
repo=Path(sys.argv[1])
p=Path(__file__).resolve().parent
g=json.loads((p/'PLAN.json').read_text())['nodes']
names={x['id'] for x in g}
assert len(g)==len(names) and all(set(x['requires'])<=names for x in g)
order=tuple(TopologicalSorter({x['id']:x['requires'] for x in g}).static_order())
assert order[-1]=='Final'
fields={'early','firstAxes','smallDeficit','smallWide','outer','braid','projective','centered','upper47','largeFirst'}
assert set(g[-1]['requires'])==fields|{'MiddleBind'}
r=list(csv.DictReader((p/'SOURCES.tsv').open(),delimiter='\t'))
for x in r:
 data=subprocess.check_output(['git','-C',str(repo),'show',x['pin']+':'+x['path']])
 assert sha256(data).hexdigest()==x['sha256'],x['path']
assert p.joinpath('PaperOrder126.log').read_text().count('depends on axioms: [propext, Classical.choice, Quot.sound]')==3
print('PASS',len(order),'work nodes; 10 open cells; one acyclic work order')
print(' -> '.join(order))
print('PASS',len(r),'pinned source byte digests')

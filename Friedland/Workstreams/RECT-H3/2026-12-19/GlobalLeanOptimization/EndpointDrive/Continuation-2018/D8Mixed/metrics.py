from pathlib import Path
import json,re,hashlib
o=Path(__file__).resolve().parent
for r in sorted((o/'log').glob('*.accepted')):
 vals=[]
 for line in r.read_text().splitlines():
  h,f=line.split(None,1)
  assert hashlib.sha256((o/f).read_bytes()).hexdigest()==h
 for suffix in ('.strict','.kernel'):
  val=json.loads(r.with_suffix(suffix).read_text().splitlines()[-1])
  assert val['exit']==0
  vals += [val['wallSeconds'],val['peakChildKiB']]
 print(r.stem,*vals,sep='\t')
print('# guard queue/hold seconds (not counted in pure Strict/K)')
for p in sorted((o/'log').glob('guard-*.tsv')):
 v=dict((k,float(t)) for k,t in (s.split('\t') for s in p.read_text().splitlines()))
 if len(v)==3: print(p.name,round(v['acquired']-v['queued'],3),round(v['released']-v['acquired'],3),sep='\t')

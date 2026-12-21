import json
from pathlib import Path
l=Path('log'); data={}
for p in sorted(l.glob('*.accepted')):
 data[p.stem]={k:json.loads((l/f'{p.stem}.{k}').read_text().splitlines()[-1]) for k in ('strict','kernel')}
g=[]
for p in sorted(l.glob('guard-*.tsv')):
 slot={}
 for line in p.read_text().splitlines():
  k,v,*rest=line.split('\t');slot[k]=float(v)
  if rest: slot['module']=rest[0]
 if 'entered' in slot: slot['entered_wait_s']=round(slot['entered']-slot['queued'],3)
 if 'left' in slot: slot['held_s']=round(slot['left']-slot['entered'],3)
 g.append(slot)
m=dict(accepted=data,guard_groups=g)
for k in ['strict','kernel']:
 m[k+'_accepted_total_seconds']=round(sum(v[k]['wallSeconds'] for v in data.values()),3)
 m[k+'_accepted_peakKiB']=max(v[k]['peakChildKiB'] for v in data.values())
print(json.dumps(m,indent=2))

from pathlib import Path
import json,re
l=Path('log');rec={}
for p in sorted(l.glob('D8Arm*1552.accepted')):
 n=p.stem
 rec[n]={k:json.loads((l/f'{n}.{k}').read_text().splitlines()[-1]) for k in ('strict','kernel')}
marks={}
for n in rec:
 p=re.fullmatch(r'D8Arm(\d+)Rows(\d+)to(\d+)1552',n)
 if p: marks.setdefault(p[1],dict(accepted_rows=0,blocks=[]));marks[p[1]]['accepted_rows']+=int(p[3])-int(p[2]);marks[p[1]]['blocks'].append(n)
for m in marks:
 ns=marks[m]['blocks']+[n for n in [f'D8ArmData{m}1552',f'D8ArmAll{m}1552',f'D8ArmDone{m}1552'] if n in rec]
 marks[m].update(dict(sealed=f'D8ArmDone{m}1552' in rec,module_count=len(ns),accepted_entries=57*marks[m]['accepted_rows']))
 for k in ('strict','kernel'):
  marks[m][k+'_seconds']=round(sum(rec[n][k]['wallSeconds'] for n in ns),3)
  marks[m][k+'_peakKiB']=max(rec[n][k]['peakChildKiB'] for n in ns)
print(json.dumps(dict(marks=marks,results=rec),indent=2))

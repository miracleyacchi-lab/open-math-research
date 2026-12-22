#!/usr/bin/env python3
"""Summarize dispatch activity, separating runnable queue, guard waits and holds."""
import csv,json,pathlib,re,statistics,sys
R=pathlib.Path.cwd()
Q=R/'h3-dispatch-1057';D=R/'h3-publish-1057/Operations'
E=[json.loads(l) for l in (Q/'events.jsonl').read_text().splitlines()]
A={r['id']:r for r in E if r['status']=='dispatched'}
F={r['id']:r for r in E if r['status']!='dispatched'}
good={}
inputs={}
for p in (Q/'inbox').glob('*.json'):
 try:inputs[p.stem]=json.loads(p.read_text())
 except ValueError:continue
for k,v in F.items():
 if v['status']=='accepted':
  x=inputs.get(k,{})
  good[(x.get('stage'),v['module'])]=v['t']
patt=r'wall=([0-9.]+) peakKiB=([0-9]+) exit=([0-9]+)'
def phases(s,m):
 def rd(p):
  return re.findall(patt,p.read_text()) if p.is_file() else []
 s=pathlib.Path(s)
 q=rd(s/f'{m}.strict.log');k=rd(s/f'{m}.kernel.log')
 return tuple(q[0] if q else ('','',''))+tuple(q[1] if len(q)>1 else ('','',''))+tuple(k[0] if k else ('','',''))
latest={}
for k,v in sorted(A.items(),key=lambda kv:kv[1]["t"]):
 x=inputs[k]
 latest[(x["stage"],x["module"])]=k
def one(k,r):
 x=inputs[k];m=x['module']
 launch=A.get(k,{}).get('t')
 sub=(Q/'inbox'/f'{k}.json').stat().st_mtime
 d=[good.get((x['stage'],m)) for m in x.get('deps',[])]
 ready=max([sub]+[t for t in d if t is not None]) if all(t is not None for t in d) else None
 readywait='' if launch is None or ready is None else f'{max(0,launch-ready):.3f}'
 return [k,x['lane'],m,r['status'],readywait,r.get('queue_s',''),r.get('external_wait_s',''),r.get('hold_s',''),*(phases(x['stage'],m) if latest.get((x['stage'],m))==k and r['status'] in ('accepted','not-accepted') else ('',)*9),r.get('source_sha256',x.get('source_sha256','')),r.get('object_sha256',''),r.get('reason','')]
rows=[]
for k,x in sorted(inputs.items()):
 r=F.get(k,{'status':'queued-not-started' if k not in A else 'active'})
 rows.append(one(k,r))
header=['job','lane','module','status','ready_to_dispatch_s','submission_to_dispatch_s','external_wait_s','hold_s',*[a+'_'+b for a in ['strict','audit','independent'] for b in ['wall_s','peak_kib','exit']], 'source_sha256','object_sha256','ticket_rejection_reason']
with (D/'QUEUE.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(rows)
rc={}
for r in rows: rc[r[3]]=rc.get(r[3],0)+1
accepted=[r for r in rows if r[3]=='accepted']
started=[r for r in rows if r[3] in ('accepted','not-accepted','not-entered','active')]
def sm(a,i):return sum(float(r[i]) for r in a if r[i]!='')
def md(a,i):
 x=[float(r[i]) for r in a if r[i]!='']
 return statistics.median(x) if x else 0
def mm(a,i):return max([int(r[i]) for r in a if r[i]!=''] or [0])
summary=(f'Ticket counts by status: {rc}.\n'
 f'Dispatched: {len(started)}; accepted: {len(accepted)}; no guard entry: {rc.get("not-entered",0)}.\n'
 f'Dispatched external wait sum: {sm(started,6):.3f}s; median: {md(started,6):.3f}s.\n'
 f'Accepted set external wait sum: {sm(accepted,6):.3f}s; holds: {sm(accepted,7):.3f}s.\n'
 f'Dispatched ready-to-dispatch median: {md(started,4):.3f}s. Dependency wait excluded for explicit deps.\n'
 f'Accepted phases strict/audit/independent: {sm(accepted,8):.3f}/{sm(accepted,11):.3f}/{sm(accepted,14):.3f}s.\n'
 f'Max accepted strict/audit/independent peak KiB: {mm(accepted,9)}/{mm(accepted,12)}/{mm(accepted,15)}.\n'
 'These event sums are not wall-clock elapsed time. Queued tickets never entered the verifier.\n')
(D/'QUEUE-SUMMARY.txt').write_text(summary)
print(summary)

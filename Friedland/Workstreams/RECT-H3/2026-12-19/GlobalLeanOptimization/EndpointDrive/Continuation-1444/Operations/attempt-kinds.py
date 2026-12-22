"""Failure classes from recorded trial outputs (unstarted and successes excluded)."""
import csv,json,re
from pathlib import Path
d=Path('h3-dispatch-1444')
with Path('h3-publish-1444/Operations/ATTEMPT-KINDS.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 w.writerow(('ticket','module','dispatcher_state','log_phase','classification','detail'))
 for raw in (d/'events.jsonl').read_text().splitlines():
  z=json.loads(raw);state=z['status']
  if state in ('accepted','already-accepted','dispatched'):continue
  n=z['id'];m=z.get('module','');detail=z.get('reason','');label=state;phase='preflight'
  if state=='not-accepted':
   p=d/'inbox'/(n+'.json')
   if p.exists():
    o=json.loads(p.read_text());r=Path(o['stage']);phase='old/final stage log may differ'
    if o['source_sha256']==z.get('source_sha256'):
     import hashlib
     fn=r/(m+'.lean')
     if fn.exists() and hashlib.sha256(fn.read_bytes()).hexdigest()==o['source_sha256']:
      s=(r/(m+'.strict.log'));k=r/(m+'.kernel.log')
      l=s.read_text() if s.is_file() else ''
      kl=k.read_text() if k.is_file() else ''
      phase='strict/audit' if not kl else 'kernel'
      if 'memout' in (l+kl).lower() or 'memory' in (l+kl).lower() and 'excessive' in (l+kl).lower(): label='memory-limit'
      elif 'exit=124' in l+kl: label='timeout'
      elif 'error(' in l or ': error:' in l: label='Lean elaboration/type/lint'
      elif 'error' in kl.lower():label='kernel rejection'
      detail=next((x.strip() for x in (kl or l).splitlines() if 'error' in x.lower()),'')[:260]
  w.writerow((n,m,state,phase,label,detail))

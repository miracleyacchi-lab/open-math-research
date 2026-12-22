#!/usr/bin/env python3
"""Root dispatcher only; consume actual K-accepted native RestoredClosed on exact Plateau."""
from pathlib import Path
import csv, hashlib, json, os
R=Path.cwd().resolve(); D=R/'h3-scope-1521/agg-387'; N=R/'h3-387-1521/native'; Q=R/'h3-dispatch-1521/inbox'
C='ThirdHistoricalNegative387RestoredClosed'; P='Plateau'
def ticket(n):return json.loads((D/n/'ticket.json').read_text())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
t=ticket(C); p=ticket(P)
f=D/'RestoredClosed.native-k.log'
a=json.loads(f.with_suffix('.native-k.json').read_text())
assert a['status']=='accepted-native-K-only' and a['module']==C
assert a['object_sha256']==t['object_sha256'] and a['closure_manifest_sha256']==t['closure_manifest_sha256']
assert a['log_sha256']==sha(f)
def rows(t):
 f=Path(t['closure_manifest']); assert sha(f)==t['closure_manifest_sha256']
 return {r['module']:r['object_sha256'] for r in csv.DictReader(f.open(),delimiter='\t')}
cr,pr=rows(t),rows(p)
assert all(cr[n]==pr[n] for n in set(cr)&set(pr)), 'Plateau overlap mismatch'
m='ThirdOfficialAfterRestored387Ends'; src=N/(m+'.lean')
paths=list(dict.fromkeys([str(N),*t['lean_path'].split(':'),*p['lean_path'].split(':')]))
t={'stage':str(N),'module':m,'lane':'early','priority':-350,'deps':['ThirdHistoricalNegative387Next'],
   'lean_path':':'.join(paths),'source_sha256':sha(src)}
dst=Q/f'early-{m}-native-1521.json'
assert not dst.exists()
tmp=dst.with_suffix('.tmp')
tmp.write_text(json.dumps(t)+'\n'); os.replace(tmp,dst)
